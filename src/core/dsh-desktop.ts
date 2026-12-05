// Talk to a running DSH desktop app over its own loopback `/api` so the secretary's turn reaches the
// session even while the app holds its write lock. Headless `dsh --session-id` resume fails with
// "already owned by an active write handle" whenever the Owner has that session open; the desktop's
// own session-controller queues the prompt internally and never contends for that lock.
//
// Auth: the app signs browser cookies with an HMAC secret stored under `client-connection/browser-session`
// in ~/.dsh/.credentials.yaml. We read that secret, forge the same v1 cookie the app would mint for a
// loopback authority, and call the unary RPC. The secret stays in memory and is never logged or returned.

import { execFile } from 'node:child_process';
import { createHash, createHmac, randomUUID } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { homedir } from 'node:os';
import { join } from 'node:path';

const dshHome = () => process.env.DSH_HOME || join(homedir(), '.dsh');
const base64url = (data: Buffer | string) => Buffer.from(data).toString('base64url');

// One pending RPC must not outlive the whole turn; `wait` is polled with a shorter server-side timeout.
const waitPollMs = 25_000;

export type PromptImage = { readonly mime: 'image/png' | 'image/jpeg' | 'image/gif' | 'image/webp'; readonly data: Uint8Array };
type PromptText = { readonly text: string; readonly sessionId: string };
// The turn finished (the session went idle) without a reply that can be shown. Unlike a poll deadline or an
// input request, its end is known.
type PromptNoReply = { readonly noReply: true; readonly sessionId: string };

// A DSH session event frame as session/wait returns it (newest first); only assistant text is read.
type WaitValue = {
  readonly reason: 'idle' | 'input-required' | 'timeout';
  readonly output: { readonly records: readonly { readonly event?: { readonly data?: { readonly message?: {
    readonly role?: string; readonly content?: readonly { readonly type?: string; readonly text?: unknown }[] } } } }[] };
};

export type DshDesktop = {
  // Resolve (idempotently create) the workspace registered over a directory, returning its id.
  workspaceFor(path: string): Promise<string>;
  // Create a session owned by a DSH workspace (so it shows under that group) or a plain directory.
  create(target: { workspaceId?: string; cwd?: string }): Promise<string>;
  // Queue one prompt on an existing session and return the assistant's final text, as the CLI's `final.text`.
  // Images ride in the first prompt as DSH image parts, so an image-capable model sees them directly.
  prompt(sessionId: string, text: string, signal?: AbortSignal, images?: readonly PromptImage[]): Promise<PromptText | PromptNoReply | undefined>;
  // Whether the session is still working on a turn or has turns queued.
  running(sessionId: string): Promise<boolean>;
};

// Every LISTEN socket whose owning process command mentions DeepSeek; the desktop app's API port is among them.
async function listenPorts(): Promise<number[]> {
  const stdout = await new Promise<string>((resolve) => {
    execFile('lsof', ['-nP', '-iTCP', '-sTCP:LISTEN', '-Fcn'], { maxBuffer: 4 * 1024 * 1024 },
      (error, out) => resolve(error ? '' : out));
  });
  let command = '';
  const ports = new Set<number>();
  for (const line of stdout.split('\n')) {
    if (line[0] === 'c') command = line.slice(1);
    else if (line[0] === 'n' && /DeepSeek/i.test(command)) {
      const match = /127\.0\.0\.1:(\d+)$/.exec(line);
      if (match) ports.add(Number(match[1]));
    }
  }
  return [...ports];
}

// Read the browser-session HMAC secret. Returns the raw key bytes, kept only in memory.
async function readSecret(home: string): Promise<Buffer | undefined> {
  let text: string;
  try { text = await readFile(join(home, '.credentials.yaml'), 'utf8'); } catch { return undefined; }
  const block = text.split('client-connection/browser-session:')[1];
  const encoded = block && /secret:\s*(\S+)/.exec(block)?.[1];
  return encoded ? Buffer.from(encoded, 'base64url') : undefined;
}

// The v1 cookie the app accepts for a loopback authority: name is sha256(authority), value is signed JSON.
function cookie(authority: string, secret: Buffer): string {
  const now = Date.now();
  const body = base64url(JSON.stringify({ version: 1, authority, issuedAt: now - 1000, expiresAt: now + 3_600_000 }));
  const signature = base64url(createHmac('sha256', secret).update(body).digest());
  return `dsh-auth-${base64url(createHash('sha256').update(authority).digest())}=v1.${body}.${signature}`;
}

// One unary `/api/<endpoint>` call. Methods with a single `request` argument pass it; no-arg methods pass `{}`.
/** DSH answered and refused the request, as opposed to a request whose fate is not known. */
class DshRejection extends Error {}

/**
 * A refused prompt never started a turn, so the turn's end is known. Marked the way a finished CLI turn is, so the
 * caller records a failed turn instead of an unknown one that would block every later turn of the session.
 */
const refusedTurnEnded = (error: unknown) => {
  if (error instanceof DshRejection) Object.defineProperty(error, 'processExited', { value: true, enumerable: false });
  return error;
};

async function unary(port: number, secret: Buffer, endpoint: string, request?: unknown, signal?: AbortSignal): Promise<unknown> {
  const authority = `127.0.0.1:${port}`;
  const response = await fetch(`http://${authority}/api/${endpoint}`, {
    method: 'POST', signal,
    headers: { cookie: cookie(authority, secret), 'content-type': 'application/json', host: authority },
    body: JSON.stringify({ type: 'client-request', rpcId: randomUUID(), method: endpoint,
      payload: { args: request === undefined ? {} : { request } } }),
  });
  const envelope = await response.json() as { result?: { ok?: boolean; value?: unknown; error?: { message?: string } } };
  if (envelope.result?.ok !== true) throw new DshRejection(`dsh ${endpoint}: ${envelope.result?.error?.message ?? response.status}`);
  return envelope.result.value;
}

function finalReply(records: WaitValue['output']['records']): { text: string } | 'none' | 'reasoning_echo' | 'interrupted' {
  // Records arrive newest first; the last assistant message of the turn is the first assistant record here.
  const message = records.find(record => record.event?.data?.message?.role === 'assistant')?.event?.data?.message;
  // A turn that stopped right after asking for a tool never got to answer: the model call failed, typically because
  // the provider takes one request at a time and another department's session was using it.
  if (message?.content?.at(-1)?.type === 'tool-call') return 'interrupted';
  const joined = (type: string) => (message?.content ?? []).filter(part => part.type === type && typeof part.text === 'string')
    .map(part => part.text as string).join('');
  const text = joined('text'), reasoning = joined('reasoning');
  if (!text.trim()) return 'none';
  // Some models copy their whole reasoning into the visible reply and stop. That is the model talking to itself,
  // not an answer for the Owner.
  const plain = (value: string) => value.replace(/\s+/g, ' ').trim();
  if (reasoning && plain(reasoning) === plain(text)) return 'reasoning_echo';
  return { text };
}

const replyAgain = '你上一条只写了自己的思考过程，他看不到也看不懂。不要再写思考，需要查的先查完，然后直接写要对他说的话。';
const carryOn = '刚才模型那边忙，这一轮没做完就断了。接着把它做完，然后直接回复。';
/** Waits before asking an interrupted turn to carry on: the provider is usually busy with another session's turn. */
export const interruptedBackoffMs = [15_000, 30_000, 45_000, 60_000, 60_000, 60_000];

// Connect to a running DSH desktop app, or return null when none is reachable (no app, no secret, no auth).
// `totalMs` bounds the whole prompt-and-wait round trip.
export async function connectDshDesktop(
  options: { home?: string; totalMs?: number; discover?: () => Promise<number[]>; backoffMs?: readonly number[] } = {},
): Promise<DshDesktop | undefined> {
  const home = options.home ?? dshHome();
  const totalMs = options.totalMs ?? 8 * 60_000;
  const secret = await readSecret(home);
  if (!secret) return undefined;
  let port: number | undefined;
  for (const candidate of await (options.discover ?? listenPorts)()) {
    // modelCatalog is a cheap no-arg read that also proves the forged cookie authenticates on this port.
    try { await unary(candidate, secret, 'session/modelCatalog'); port = candidate; break; } catch { /* not the app */ }
  }
  if (port === undefined) return undefined;

  const call = (endpoint: string, request?: unknown, signal?: AbortSignal) => unary(port, secret, endpoint, request, signal);
  return {
    async workspaceFor(path) {
      const value = await call('workspace/create', { path }) as { workspace: { workspaceId: string } };
      return value.workspace.workspaceId;
    },
    async create(target) {
      const value = await call('session/create', target) as { sessionId: string };
      return value.sessionId;
    },
    async running(sessionId) {
      const state = await call('session/state', { sessionId }) as { running?: boolean; active?: boolean; queue?: unknown[] };
      return state.running === true || state.active === true || (state.queue?.length ?? 0) > 0;
    },
    async prompt(sessionId, text, signal, images = []) {
      const submit = async (content: string, attached: readonly PromptImage[] = []) => {
        const before = await call('session/state', { sessionId }, signal).catch(error => { throw refusedTurnEnded(error); }) as { cursor: number };
        await call('session/prompt', { requestId: randomUUID(), sessionId, mode: 'queue',
          content: [{ type: 'text', text: content },
            ...attached.map(image => ({ type: 'image', mediaType: image.mime, data: Buffer.from(image.data).toString('base64') }))] }, signal)
          .catch(error => { throw refusedTurnEnded(error); });
        return before.cursor;
      };
      let cursor = await submit(text, images), askedAgain = false, interruptions = 0;
      const deadline = Date.now() + totalMs;
      while (Date.now() < deadline) {
        const wait = await call('session/wait',
          { sessionId, timeoutMs: Math.min(waitPollMs, Math.max(1000, deadline - Date.now())), afterSeq: cursor },
          signal) as WaitValue;
        if (wait.reason === 'idle' && wait.output.records.length > 0) {
          const reply = finalReply(wait.output.records);
          if (typeof reply === 'object') return { text: reply.text, sessionId };
          // Ask once for the actual answer in the same conversation; a second miss ends the turn without a reply.
          if (reply === 'reasoning_echo' && !askedAgain) { askedAgain = true; cursor = await submit(replyAgain); continue; }
          if (reply === 'interrupted' && interruptions < (options.backoffMs ?? interruptedBackoffMs).length
            && Date.now() + (options.backoffMs ?? interruptedBackoffMs)[interruptions] < deadline) {
            await new Promise(resolve => setTimeout(resolve, (options.backoffMs ?? interruptedBackoffMs)[interruptions++]));
            signal?.throwIfAborted();
            cursor = await submit(carryOn);
            continue;
          }
          return { noReply: true, sessionId };
        }
        if (wait.reason === 'input-required') return undefined;
      }
      // Out of time. Stop the turn so its end is known and the caller can move on; only a stop DSH cannot
      // confirm leaves the outcome unknown.
      try {
        await call('session/cancel', { sessionId });
        for (let check = 0; check < 20; check++) {
          const state = await call('session/state', { sessionId }) as { running?: boolean };
          if (state.running === false) return { noReply: true, sessionId };
          await new Promise(resolve => setTimeout(resolve, 500));
        }
      } catch { /* the stop is not confirmed */ }
      return undefined;
    },
  };
}
