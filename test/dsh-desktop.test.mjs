import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createServer } from 'node:http';
import { mkdtemp, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { createHash, createHmac, randomBytes } from 'node:crypto';
import { connectDshDesktop } from '../dist/core/dsh-desktop.js';

const SECRET = randomBytes(32);

// Mint a .dsh home whose browser-session secret is SECRET, so the module forges a cookie we can verify.
async function fakeHome() {
  const home = await mkdtemp(join(tmpdir(), 'dsh-home-'));
  await writeFile(join(home, '.credentials.yaml'),
    `records:\n  client-connection/browser-session:\n    kind: grant\n    payload:\n      version: 1\n      secret: ${SECRET.toString('base64url')}\n`);
  return home;
}

// A stand-in for the desktop /api: it verifies the forged cookie, then answers the session RPCs.
function fakeDsh(handlers) {
  const server = createServer((req, res) => {
    let body = '';
    req.on('data', chunk => { body += chunk; });
    req.on('end', () => {
      const endpoint = req.url.slice('/api/'.length);
      const authority = `127.0.0.1:${server.address().port}`;
      const name = `dsh-auth-${createHash('sha256').update(authority).digest('base64url')}`;
      const cookie = (req.headers.cookie ?? '').split(';').map(s => s.trim()).find(s => s.startsWith(`${name}=`));
      const value = cookie?.slice(name.length + 1) ?? '';
      const [version, payload, signature] = value.split('.');
      const ok = version === 'v1' && signature === createHmac('sha256', SECRET).update(payload).digest('base64url');
      const rpcId = JSON.parse(body).rpcId;
      if (!ok) { res.end(JSON.stringify({ type: 'server-response', rpcId, result: { ok: false, error: { message: 'unauthenticated' } } })); return; }
      let value2;
      try { value2 = handlers[endpoint]?.(JSON.parse(body).payload.args); }
      catch (error) { res.end(JSON.stringify({ type: 'server-response', rpcId, result: { ok: false, error: { message: error.message } } })); return; }
      res.end(JSON.stringify({ type: 'server-response', rpcId, result: { ok: true, value: value2 ?? {} } }));
    });
  });
  return new Promise(resolve => server.listen(0, '127.0.0.1', () => resolve(server)));
}

test('desktop API: prompt queues and returns the assistant final text', async () => {
  const home = await fakeHome();
  const prompts = [];
  const server = await fakeDsh({
    'session/modelCatalog': () => ({ models: [] }),
    'session/state': () => ({ cursor: 10, active: false, running: false, queue: [], pendingInput: [] }),
    'session/prompt': ({ request }) => { prompts.push(request); return { accepted: true }; },
    'session/wait': () => ({ reason: 'idle', output: { records: [
      { event: { data: { message: { role: 'assistant', content: [{ type: 'reasoning', text: 'think' }, { type: 'text', text: '收到。' }] } } } },
    ] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, discover: async () => [server.address().port] });
  assert.ok(desktop, 'app should be reachable');
  const result = await desktop.prompt('session-x', '你好', undefined);
  assert.deepEqual(result, { text: '收到。', sessionId: 'session-x' });
  assert.equal(prompts[0].mode, 'queue');
  assert.equal(prompts[0].content[0].text, '你好');
  server.close();
});

test('desktop API: pictures go into the prompt as DSH image parts', async () => {
  const home = await fakeHome();
  const prompts = [];
  const server = await fakeDsh({
    'session/modelCatalog': () => ({ models: [] }),
    'session/state': () => ({ cursor: 1 }),
    'session/prompt': ({ request }) => { prompts.push(request); return { accepted: true }; },
    'session/wait': () => ({ reason: 'idle', output: { records: [
      { event: { data: { message: { role: 'assistant', content: [{ type: 'text', text: '看到截图了。' }] } } } },
    ] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, discover: async () => [server.address().port] });
  const png = Buffer.from([0x89, 0x50, 0x4e, 0x47]);
  await desktop.prompt('session-x', '看这张', undefined, [{ mime: 'image/png', data: png }]);
  assert.deepEqual(prompts[0].content, [{ type: 'text', text: '看这张' },
    { type: 'image', mediaType: 'image/png', data: png.toString('base64') }]);
  server.close();
});

test('desktop API: a prompt DSH refuses ends the turn instead of leaving it unknown', async () => {
  const home = await fakeHome();
  const server = await fakeDsh({
    'session/modelCatalog': () => ({ models: [] }),
    'session/state': () => ({ cursor: 1 }),
    'session/prompt': () => { throw new Error('Model "group/deepseekv41flash" does not support image input.'); },
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, discover: async () => [server.address().port] });
  const { processExited } = await import('../dist/core/agent-session-runner.js');
  const error = await desktop.prompt('session-x', '看这张', undefined, [{ mime: 'image/png', data: Buffer.from([1]) }]).then(() => undefined, value => value);
  assert.match(error.message, /does not support image input/);
  assert.equal(processExited(error), true);
  server.close();
});

test('desktop API: running reports a session with a turn in progress or queued', async () => {
  const home = await fakeHome();
  const states = { idle: { running: false, active: false, queue: [] }, busy: { running: true }, queued: { running: false, queue: [{}] } };
  const server = await fakeDsh({
    'session/modelCatalog': () => ({ models: [] }),
    'session/state': ({ request }) => states[request.sessionId],
  });
  const desktop = await connectDshDesktop({ home, discover: async () => [server.address().port] });
  assert.deepEqual([await desktop.running('idle'), await desktop.running('busy'), await desktop.running('queued')], [false, true, true]);
  server.close();
});

test('desktop API: create joins a workspace and returns the new session id', async () => {
  const home = await fakeHome();
  let created;
  const server = await fakeDsh({
    'session/modelCatalog': () => ({ models: [] }),
    'session/create': ({ request }) => { created = request; return { sessionId: 'session-new' }; },
  });
  const desktop = await connectDshDesktop({ home, discover: async () => [server.address().port] });
  const sid = await desktop.create({ workspaceId: 'ws-1' });
  assert.equal(sid, 'session-new');
  assert.equal(created.workspaceId, 'ws-1');
  server.close();
});

test('desktop API: workspaceFor resolves a workspace id by directory path', async () => {
  const home = await fakeHome();
  let path;
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'workspace/create': ({ request }) => { path = request.path; return { workspace: { workspaceId: 'ws-9' }, created: false }; },
  });
  const desktop = await connectDshDesktop({ home, discover: async () => [server.address().port] });
  assert.equal(await desktop.workspaceFor('/x/secretary'), 'ws-9');
  assert.equal(path, '/x/secretary');
  server.close();
});

test('desktop API: no secret means no desktop client, so the caller falls back to headless', async () => {
  const home = await mkdtemp(join(tmpdir(), 'dsh-empty-'));
  const desktop = await connectDshDesktop({ home, discover: async () => [1] });
  assert.equal(desktop, undefined);
});

test('desktop API: a port that rejects the cookie is skipped', async () => {
  const home = await fakeHome();
  // modelCatalog is the auth probe; a server that always 401s should leave no usable port.
  const server = await new Promise(resolve => {
    const s = createServer((req, res) => {
      let b = ''; req.on('data', c => { b += c; });
      req.on('end', () => res.end(JSON.stringify({ type: 'server-response', rpcId: JSON.parse(b).rpcId, result: { ok: false, error: { message: 'nope' } } })));
    });
    s.listen(0, '127.0.0.1', () => resolve(s));
  });
  const desktop = await connectDshDesktop({ home, discover: async () => [server.address().port] });
  assert.equal(desktop, undefined);
  server.close();
});

test('desktop API: a reply that only echoes the reasoning is asked for again once in the same session', async () => {
  const home = await fakeHome();
  const prompts = [], thinking = 'Now the time is 13:42. Let me re-read decisions to see current state.';
  const echo = { event: { data: { message: { role: 'assistant', content: [{ type: 'reasoning', text: thinking }, { type: 'text', text: thinking + '\n' }] } } } };
  const answer = { event: { data: { message: { role: 'assistant', content: [{ type: 'reasoning', text: 'answer now' }, { type: 'text', text: '今天有 1 件要你定。' }] } } } };
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: prompts.length * 10 }),
    'session/prompt': ({ request }) => { prompts.push(request.content[0].text); return { accepted: true }; },
    'session/wait': ({ request }) => ({ reason: 'idle', output: { records: [request.afterSeq === 0 ? echo : answer] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, discover: async () => [server.address().port] });
  assert.deepEqual(await desktop.prompt('session-x', '早报', undefined), { text: '今天有 1 件要你定。', sessionId: 'session-x' });
  assert.equal(prompts.length, 2); assert.match(prompts[1], /思考过程/);
  server.close();
});

test('desktop API: a turn cut off by a busy model is resumed in the same session after a wait', async () => {
  const home = await fakeHome();
  const prompts = [];
  const cut = { event: { data: { message: { role: 'assistant', content: [{ type: 'reasoning', text: 'look up sessions' },
    { type: 'tool-call', id: 'call-1', name: 'run_code', arguments: '{}' }] } } } };
  const answer = { event: { data: { message: { role: 'assistant', content: [{ type: 'text', text: '是那个会话，我接着派。' }] } } } };
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: prompts.length * 10 }),
    'session/prompt': ({ request }) => { prompts.push(request.content[0].text); return { accepted: true }; },
    'session/wait': () => ({ reason: 'idle', output: { records: [prompts.length < 3 ? cut : answer] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, backoffMs: [10, 10, 10], discover: async () => [server.address().port] });
  assert.deepEqual(await desktop.prompt('session-x', '不是这个会话吗？', undefined), { text: '是那个会话，我接着派。', sessionId: 'session-x' });
  assert.equal(prompts.length, 3, 'two interrupted turns are each continued once');
  assert.match(prompts[1], /模型那边忙/);
  const stuck = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: 0 }),
    'session/prompt': () => ({ accepted: true }),
    'session/wait': () => ({ reason: 'idle', output: { records: [cut] } }),
  });
  const busy = await connectDshDesktop({ home, totalMs: 5000, backoffMs: [10], discover: async () => [stuck.address().port] });
  assert.deepEqual(await busy.prompt('session-y', '在吗', undefined), { noReply: true, sessionId: 'session-y' }, 'retries are bounded');
  server.close(); stuck.close();
});

test('desktop API: a turn that ends without a usable reply is reported as finished, not unknown', async () => {
  const home = await fakeHome();
  let prompts = 0;
  const thinking = 'I should check the reports first.';
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: prompts * 10 }),
    'session/prompt': () => { prompts++; return { accepted: true }; },
    'session/wait': () => ({ reason: 'idle', output: { records: [
      { event: { data: { message: { role: 'assistant', content: [{ type: 'reasoning', text: thinking }, { type: 'text', text: thinking }] } } } }] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 5000, discover: async () => [server.address().port] });
  assert.deepEqual(await desktop.prompt('session-x', '早报', undefined), { noReply: true, sessionId: 'session-x' });
  assert.equal(prompts, 2, 'the reply is asked for again only once');
  server.close();
});

test('desktop API: a turn still running at the deadline is cancelled and reported finished once it stops', async () => {
  const home = await fakeHome();
  let cancelled = 0, running = true;
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: 3, running }),
    'session/prompt': () => ({ accepted: true }),
    'session/wait': () => ({ reason: 'timeout', output: { records: [] } }),
    'session/cancel': () => { cancelled++; running = false; return {}; },
  });
  const desktop = await connectDshDesktop({ home, totalMs: 1, discover: async () => [server.address().port] });
  assert.deepEqual(await desktop.prompt('session-x', '查一下', undefined), { noReply: true, sessionId: 'session-x' });
  assert.equal(cancelled, 1);
  server.close();
});

test('desktop API: a deadline whose cancel is not confirmed keeps the outcome unknown', async () => {
  const home = await fakeHome();
  const server = await fakeDsh({
    'session/modelCatalog': () => ({}),
    'session/state': () => ({ cursor: 3, running: true }),
    'session/prompt': () => ({ accepted: true }),
    'session/wait': () => ({ reason: 'timeout', output: { records: [] } }),
  });
  const desktop = await connectDshDesktop({ home, totalMs: 1, discover: async () => [server.address().port] });
  assert.equal(await desktop.prompt('session-x', '查一下', undefined), undefined);
  server.close();
});
