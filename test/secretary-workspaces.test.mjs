import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { promisify } from 'node:util';
import { test } from 'node:test';
import { EmployeeTeam } from '../dist/core/employee-team.js';
import { Governance } from '../dist/core/governance.js';
import { SecretaryAgent } from '../dist/core/secretary-agent.js';
import { Storage } from '../dist/core/storage.js';
import { WorkspaceRegistry } from '../dist/core/workspace-registry.js';

async function setup(t,{legacySession=false}={}) {
  const root=await mkdtemp(join(tmpdir(),'perpetua-secretary-workspaces-'));
  const dataDirectory=join(root,'data'),legacyHome=join(dataDirectory,'secretary');await mkdir(legacyHome,{recursive:true});
  const legacyMemory='# Secretary memory\n\nKeep the existing Owner notes.\n';
  await writeFile(join(legacyHome,'memory.md'),legacyMemory);await writeFile(join(legacyHome,'legacy-note.txt'),'Unmoved legacy material.\n');
  const storage=await Storage.open(':memory:'),clock={value:Date.parse('2026-12-04T01:00:00Z')},now=()=>clock.value;
  t.after(async()=>{storage.close();await rm(root,{recursive:true,force:true});});
  const governance=new Governance(storage,{now}),team=new EmployeeTeam(storage.db,'owner',now);team.initializeDefaults();
  const assigned=team.resolveRecipient({role:'secretary'});assert.equal(assigned.status,'resolved');
  const employeeId=assigned.employeeId;
  for(const [index,command] of [
    {type:'CreateProject',payload:{title:'Alpha project',workspace:join(root,'alpha')}},
    {type:'ActivateCharter',expectedVersion:1,payload:{purpose:'A bounded existing project.',reportIntervalMs:60_000}},
  ].entries())assert.equal(governance.command('owner',{version:1,commandId:'fixture-project-'+index,projectId:'alpha',...command}).verdict,'allow');
  if(legacySession)storage.db.prepare('INSERT INTO secretary_sessions(owner_id,agent,session_id,started_at,turns) VALUES (?,?,?,?,?)')
    .run('owner','codex','legacy-secretary-native',now()-1000,2);
  const calls=[],quotaChecks=[];
  let agent={kind:'codex',bin:'unused-real-agent'},registry=new WorkspaceRegistry(storage.db,'owner',{dataDirectory,now});
  let respond=async(_input,call)=>({text:'Saved secretary answer '+calls.length+'.',sessionId:call.nativeSessionId});
  let quotaHook=async()=>{},running=async()=>undefined;
  const config={workspace:legacyHome,now,agent:()=>agent,notify:async()=>{},sessionRunning:(...args)=>running(...args),
    checkQuota:async kind=>{quotaChecks.push(kind);await quotaHook(kind);},
    turn:async input=>{
      const nativeSessionId=input.sessionId ?? input.agent.kind+'-secretary-native-'+(calls.length+1);
      const call={workspace:input.workspace,sessionId:input.sessionId,nativeSessionId,agent:input.agent.kind,prompt:input.prompt,
        self:await readFile(join(input.workspace,'context','self.md'),'utf8')};
      calls.push(call);
      input.turn?.onNative?.({backend:input.agent.kind,cwd:input.workspace,nativeSessionId,
        capabilities:{persistent:true,historyReadable:false,resumable:true,openable:false}});
      return respond(input,call);
    },
  };
  const restart=()=>{
    registry=new WorkspaceRegistry(storage.db,'owner',{dataDirectory,now});
    return new SecretaryAgent(storage.db,governance,'owner',{...config,workspaces:registry});
  };
  const secretary=restart();
  return {root,dataDirectory,legacyHome,legacyMemory,storage,clock,governance,team,employeeId,calls,quotaChecks,secretary,restart,
    get registry(){return registry;},setAgent:value=>{agent=value;},setResponder:value=>{respond=value;},setQuotaHook:value=>{quotaHook=value;},setRunning:value=>{running=value;}};
}

test('the tracked secretary preserves the legacy home and native conversation across messages and restart',async t=>{
  const context=await setup(t,{legacySession:true}),{secretary,calls,employeeId,legacyHome,legacyMemory,storage,clock}=context;
  secretary.say('First Owner message.','legacy-message-one');assert.equal(await secretary.answerNext(),true);
  clock.value+=1000;const restarted=context.restart();
  restarted.say('Second Owner message.','legacy-message-two');assert.equal(await restarted.answerNext(),true);
  assert.deepEqual(calls.map(call=>call.sessionId),['legacy-secretary-native','legacy-secretary-native']);
  assert.ok(calls.every(call=>call.workspace===legacyHome));
  assert.equal(await readFile(join(legacyHome,'memory.md'),'utf8'),legacyMemory);
  assert.equal(await readFile(join(legacyHome,'legacy-note.txt'),'utf8'),'Unmoved legacy material.\n');
  const homes=context.registry.overview({employeeId}).personalSpaces;
  assert.equal(homes.length,1);assert.equal(homes[0].path,legacyHome);
  const sessions=context.registry.sessions({employeeId});assert.equal(sessions.length,1);
  assert.equal(sessions[0].scopeKind,'owner');assert.equal(sessions[0].projectId,null);
  assert.equal(sessions[0].taskRef,'secretary:'+employeeId);assert.equal(sessions[0].nativeSessionId,'legacy-secretary-native');
  assert.deepEqual(sessions[0].uses.map(use=>use.operationId),['secretary-message:legacy-message-one','secretary-message:legacy-message-two']);
  assert.equal(sessions[0].sourceRef,'secretary_sessions:owner');
  assert.equal(storage.db.prepare('SELECT count(*) AS n FROM department_calls').get().n,2);
  assert.deepEqual(context.quotaChecks,['codex','codex']);
  assert.equal(restarted.session().turns,4);
});

test('withdrawing a general memory during quota admission refreshes the actual context and starts a fresh native conversation',async t=>{
  const context=await setup(t),{team,employeeId,clock,secretary,calls}=context;
  const marker='Use this remembered preference only while it remains current.';
  assert.equal(team.memories.record({employeeId,memoryId:'general-note',text:marker,sourceRef:'Owner preference',sourceDigest:'a'.repeat(64),
    validUntil:clock.value+60_000}).status,'recorded');
  assert.equal(team.memories.record({employeeId,memoryId:'project-note',projectId:'alpha',text:'PROJECT-ONLY-NOTE',sourceRef:'Project observation',
    sourceDigest:'b'.repeat(64),validUntil:clock.value+60_000}).status,'recorded');
  secretary.say('Use the current general context.','memory-message-one');assert.equal(await secretary.answerNext(),true);
  assert.match(calls[0].self,new RegExp(marker));assert.doesNotMatch(calls[0].self,/PROJECT-ONLY-NOTE/);
  const first=context.registry.sessions({employeeId})[0];
  context.setQuotaHook(async()=>{
    await new Promise(resolve=>setImmediate(resolve));
    assert.equal(team.memories.withdraw({employeeId,memoryId:'general-note',expectedVersion:1}),true);
  });
  clock.value+=1000;secretary.say('Continue with the current profile.','memory-message-two');
  assert.equal(await secretary.answerNext(),true);
  assert.equal(calls.length,2);assert.equal(calls[1].sessionId,null,'a previously consumed memory is not resumed into the next native context');
  assert.doesNotMatch(calls[1].self,new RegExp(marker));assert.doesNotMatch(calls[1].self,/PROJECT-ONLY-NOTE/);
  assert.match(calls[1].prompt,/先读 AGENTS\.md 和 memory\.md/);
  const current=context.registry.sessions({employeeId}).find(session=>session.nativeSessionId===calls[1].nativeSessionId);
  assert.ok(current);assert.notEqual(current.sessionRef,first.sessionRef);assert.equal(current.predecessorSessionRef,first.sessionRef);
  assert.notEqual(current.contextDigest,first.contextDigest);
  assert.equal(context.registry.session(first.sessionRef).nativeSessionId,calls[0].nativeSessionId,'the old native record remains available for audit');
  assert.deepEqual(context.quotaChecks,['codex','codex'],'each actual invocation checks quota once, including the refreshed admission');
});

test('a completed secretary receipt replays after a tool changes the project and the message acknowledgement is interrupted',async t=>{
  const context=await setup(t),{secretary,storage,clock,governance}=context;
  const abort=new AbortController(),messageId='completed-before-message-commit';let toolInvocations=0;
  context.setResponder(async(input,call)=>{
    toolInvocations++;
    const tool=await promisify(execFile)(join(input.workspace,'perpetua'),['pause','alpha'],{cwd:input.workspace,encoding:'utf8',timeout:10_000});
    assert.match(tool.stdout,/暂停|停/);
    abort.abort();
    return {text:'The pause was recorded; this is the durable final answer.',sessionId:call.nativeSessionId};
  });
  secretary.say('Pause alpha.','completed-before-message-commit');
  assert.equal(await secretary.answerNext(abort.signal),false,'the message acknowledgement is interrupted after a successful native call');
  assert.equal(secretary.messages(30,messageId)[0].state,'thinking');
  assert.equal(governance.status('owner').find(project=>project.id==='alpha').state,'paused');
  const saved=context.registry.sessions().flatMap(session=>session.uses).find(use=>use.operationId==='secretary-message:'+messageId);
  assert.equal(saved.state,'finished');assert.equal(saved.receipt.outcome,'completed');
  assert.equal(context.registry.readArtifact(saved.receipt.outputRef).content,'The pause was recorded; this is the durable final answer.');
  const projectVersion=governance.status('owner').find(project=>project.id==='alpha').version;
  clock.value+=1000;const restarted=context.restart();
  assert.equal(await restarted.answerNext(),true);
  assert.equal(context.calls.length,1);assert.equal(toolInvocations,1,'the original tool action is not repeated');
  assert.equal(context.quotaChecks.length,1,'a stored answer is not a new provider admission');
  const recovered=restarted.messages(30,messageId)[0];assert.equal(recovered.state,'answered');
  assert.equal(recovered.reply,'The pause was recorded; this is the durable final answer.');
  assert.equal(governance.status('owner').find(project=>project.id==='alpha').version,projectVersion);
  assert.equal(storage.db.prepare('SELECT count(*) AS n FROM department_calls').get().n,1);
  assert.equal(storage.db.prepare("SELECT count(*) AS n FROM secretary_tool_receipts WHERE state='completed'").get().n,1);
});

test('a secretary answer larger than the receipt limit is retained as an Owner-scoped artifact and replays without another invocation',async t=>{
  const context=await setup(t),{secretary,employeeId,clock}=context;
  const abort=new AbortController(),messageId='large-completed-answer';
  const output='A complete durable answer.\n'+'x'.repeat(180_000)+'\nThe original final line.';
  context.setResponder(async(_input,call)=>{abort.abort();return {text:output,sessionId:call.nativeSessionId};});
  secretary.say('Return the complete saved result.',messageId);
  assert.equal(await secretary.answerNext(abort.signal),false);
  assert.equal(secretary.messages(30,messageId)[0].state,'thinking');
  const session=context.registry.sessions({employeeId})[0];
  const use=session.uses.find(item=>item.operationId==='secretary-message:'+messageId);
  assert.equal(use.state,'finished');assert.equal(use.receipt.outcome,'completed');
  assert.equal(typeof use.receipt.outputRef,'string','the complete answer is referenced from durable material');
  assert.ok(JSON.stringify(use.receipt).length<128_000,'the call receipt remains within its existing limit even when the answer is large');
  const material=context.registry.readArtifact(use.receipt.outputRef);
  assert.equal(material.status,'read',JSON.stringify(material));assert.equal(material.content,output);
  assert.equal(material.artifact.employeeId,employeeId);assert.equal(material.artifact.sessionRef,session.sessionRef);
  assert.equal(material.artifact.projectId,null,'Owner coordination must not borrow an unrelated business project to store its answer');
  clock.value+=1000;const restarted=context.restart();
  assert.equal(await restarted.answerNext(),true);assert.equal(context.calls.length,1);assert.equal(context.quotaChecks.length,1);
  const message=restarted.messages(30,messageId)[0];assert.equal(message.state,'answered');assert.equal(message.reply,output.slice(0,8000));
  assert.equal(context.registry.readArtifact(use.receipt.outputRef).content,output,'the full artifact survives the message display limit');
});

test('an unknown secretary invocation keeps its actual native ID and blocks another message even after switching backends',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  // A failure whose end is not known (for example a lost desktop connection) leaves the invocation unknown.
  context.setResponder(async()=>{throw new Error('desktop connection lost');});
  secretary.say('The execution result will be lost.','unknown-first');assert.equal(await secretary.answerNext(),true);
  const unknown=context.registry.sessions({employeeId})[0];assert.equal(unknown.state,'unknown');
  assert.equal(unknown.nativeSessionId,context.calls[0].nativeSessionId);assert.equal(unknown.activeOperationId,'secretary-message:unknown-first');
  context.setAgent({kind:'claude',bin:'unused-other-agent'});
  const restarted=context.restart();restarted.say('New message while the first call is unknown.','unknown-next');
  assert.equal(await restarted.answerNext(),true);
  assert.equal(context.calls.length,1,'neither a new message nor a different backend bypasses the unknown execution');
  assert.equal(context.quotaChecks.length,1);
  assert.match(restarted.messages(30,'unknown-next')[0].reply,/核对/);
  assert.equal(context.registry.sessions({employeeId}).length,1);
  assert.equal(context.registry.session(unknown.sessionRef).activeOperationId,'secretary-message:unknown-first');
});

test('the secretary settles an unknown turn itself: at once when its session is idle, never while it still runs',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  context.setResponder(async()=>{throw new Error('desktop connection lost');});
  secretary.say('The result of this turn is lost.','lost-turn');assert.equal(await secretary.answerNext(),true);
  const [stuck]=context.registry.sessions({employeeId});assert.equal(stuck.state,'unknown');
  context.setResponder(async(_input,call)=>({text:'Back again.',sessionId:call.nativeSessionId}));

  const asked=[];
  context.setRunning(async(backend,nativeSessionId)=>{asked.push([backend,nativeSessionId]);return true;});
  context.clock.value+=60*60_000;
  secretary.say('Still running?','while-running');assert.equal(await secretary.answerNext(),true);
  assert.match(secretary.messages(30,'while-running')[0].reply,/核对/,'a session that still runs is never settled, however old');
  assert.deepEqual(asked[0],['codex',context.calls[0].nativeSessionId]);

  context.setRunning(async()=>false);
  secretary.say('Are you back?','after-idle');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'after-idle')[0].state,'answered');
  const settled=context.registry.session(stuck.sessionRef);
  assert.equal(settled.uses[0].receipt.outcome,'failed');assert.equal(settled.uses[0].receipt.evidence.processStopped,true);
  assert.match(settled.uses[0].receipt.evidence.text,/秘书自动核对/);
  assert.equal(context.calls.at(-1).sessionId,null,'the settled native session is not resumed');
});

test('an unknown turn whose backend cannot be asked is settled once it is older than any turn may run',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  context.setResponder(async()=>{throw new Error('desktop connection lost');});
  secretary.say('Lost.','lost-cli');assert.equal(await secretary.answerNext(),true);
  context.setResponder(async(_input,call)=>({text:'Recovered.',sessionId:call.nativeSessionId}));
  context.clock.value+=9*60_000;
  secretary.say('Too soon.','too-soon');assert.equal(await secretary.answerNext(),true);
  assert.match(secretary.messages(30,'too-soon')[0].reply,/核对/);
  context.clock.value+=60_000;
  secretary.say('Now?','after-limit');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'after-limit')[0].state,'answered');
  assert.match(context.registry.sessions({employeeId}).find(item=>item.uses.some(use=>use.operationId==='secretary-message:lost-cli'))
    .uses[0].receipt.evidence.text,/超过 10 分钟/);
});

test('a finished turn without a reply fails that message only and the next message starts a fresh native session',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  context.setResponder(async()=>undefined);
  secretary.say('This turn returns no reply.','no-reply');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'no-reply')[0].state,'failed');
  const [failed]=context.registry.sessions({employeeId});
  assert.equal(failed.uses[0].state,'finished');assert.equal(failed.uses[0].receipt.outcome,'failed');
  assert.equal(failed.state,'unavailable');
  context.setResponder(async(_input,call)=>({text:'Back to work.',sessionId:call.nativeSessionId}));
  secretary.say('Are you there?','after-no-reply');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'after-no-reply')[0].state,'answered');
  assert.equal(context.calls.length,2);assert.equal(context.calls[1].sessionId,null,'the failed native session is not resumed');
  const fresh=context.registry.sessions({employeeId}).find(item=>item.sessionRef!==failed.sessionRef);
  assert.ok(fresh);assert.equal(fresh.predecessorSessionRef,failed.sessionRef);
});

test('a CLI that exited with an error fails the turn instead of blocking later messages',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  context.setResponder(async()=>{const error=new Error('Command failed: exit 1');Object.defineProperty(error,'processExited',{value:true});throw error;});
  secretary.say('The CLI exits with an error.','cli-exit');assert.equal(await secretary.answerNext(),true);
  assert.equal(context.registry.sessions({employeeId})[0].uses[0].receipt.outcome,'failed');
  context.setResponder(async(_input,call)=>({text:'Recovered.',sessionId:call.nativeSessionId}));
  secretary.say('Try again.','cli-exit-next');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'cli-exit-next')[0].state,'answered');assert.equal(context.calls[1].sessionId,null);
});

test('a quota refusal withdraws the unlaunched intent so the next message can still start',async t=>{
  const context=await setup(t),{secretary,employeeId}=context;
  context.setQuotaHook(async()=>{throw new Error('provider quota exhausted');});
  secretary.say('Rejected by quota.','quota-refused');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'quota-refused')[0].state,'failed');
  const [refused]=context.registry.sessions({employeeId});
  assert.equal(refused.uses[0].state,'finished');assert.equal(refused.uses[0].receipt.outcome,'not_started');
  assert.equal(context.calls.length,0);
  context.setQuotaHook(async()=>{});
  secretary.say('Quota is back.','quota-restored');assert.equal(await secretary.answerNext(),true);
  assert.equal(secretary.messages(30,'quota-restored')[0].state,'answered');assert.equal(context.calls.length,1);
});

test('a replacement secretary receives a separate home and native context while the predecessor remains inspectable',async t=>{
  const context=await setup(t,{legacySession:true}),{secretary,team,employeeId,legacyHome,legacyMemory,clock}=context;
  secretary.say('Let the original secretary respond.','before-secretary-change');assert.equal(await secretary.answerNext(),true);
  const oldSession=context.registry.sessions({employeeId})[0];
  const replacement=team.save({name:'Replacement secretary',department:'secretary',role:'secretary',runtime:'codex',
    instructions:'Keep an independent work context and cite actual receipts.'});assert.ok(replacement);
  const role=team.overview().defaults.find(item=>item.role==='secretary');
  assert.equal(team.setRoleDefault({role:'secretary',employeeId:replacement,enabled:true,expectedVersion:role.version}),true);
  clock.value+=1000;secretary.say('The new secretary should take this message.','after-secretary-change');
  assert.equal(await secretary.answerNext(),true);
  assert.equal(context.calls.length,2);const next=context.calls[1];
  assert.equal(next.sessionId,null);assert.equal(next.workspace,join(context.dataDirectory,'employees',replacement));
  assert.notEqual(next.workspace,legacyHome);assert.match(next.self,new RegExp(replacement));
  assert.equal(await readFile(join(legacyHome,'memory.md'),'utf8'),legacyMemory);
  assert.doesNotMatch(await readFile(join(next.workspace,'memory.md'),'utf8'),/Keep the existing Owner notes/);
  const current=context.registry.sessions({employeeId:replacement});assert.equal(current.length,1);
  assert.equal(current[0].taskRef,'secretary:'+replacement);assert.notEqual(current[0].sessionRef,oldSession.sessionRef);
  assert.equal(context.registry.session(oldSession.sessionRef).cwd,legacyHome);
  assert.equal(context.registry.session(oldSession.sessionRef).nativeSessionId,'legacy-secretary-native');
});
