import {getStore} from '@netlify/blobs';
import {createHash, createHmac, randomBytes, randomInt, scrypt, timingSafeEqual} from 'node:crypto';
import {isIP} from 'node:net';
import {promisify} from 'node:util';
export const config={path:'/api/game'};

const OWNER_ID='580169',COOWNER_ID='454914';
const day=86400000, hashPass=promisify(scrypt);
const hex=n=>randomBytes(n).toString('hex');
const sha=s=>createHash('sha256').update(s).digest('hex');
const fail=(status,message,code='')=>{throw Object.assign(new Error(message),{status,code,expose:true})};
const fixedRole=id=>String(id)===OWNER_ID?'owner':String(id)===COOWNER_ID?'coowner':'';
const roleOf=(db,x)=>fixedRole(x.id)||(String(db.helper)===String(x.id)?'vega':'');
const view=x=>({id:String(x.id),name:x.name,tag:fixedRole(x.id)?'rgb':x.tag==='rgb'?'':x.tag||'',skin:x.skin||0,best:x.best||0,glove:inventory(x).glove,badge:fixedRole(x.id)==="coowner"?"CO-OWNER":fixedRole(x.id)?"OWNER":""});
const initial=()=>({users:{},sessions:{},bans:{ips:[],devs:[]},tries:{},helper:''});
const members=db=>Object.values(db.users);
const normalize=s=>String(s??'').normalize('NFC').trim().replace(/ +/g,' ');
const username=s=>{
 const n=normalize(s);
 if(!/^[\p{L}\p{N}_ ]{3,16}$/u.test(n))fail(400,'Use de 3 a 16 letras, números, espaços ou _.');
 return n
};
const live=(ban,now)=>!!ban&&(!ban.until||ban.until>now);
const ident=(db,type,v)=>v?createHmac('sha256',db.indexSecret).update(type+'|'+v).digest('hex'):'';
function prepare(db){
 db.users??={};db.sessions??={};db.tries??={};db.bans??={};db.blocks??={};db.expiry??={};
 if(db.indexSecret)return;
 db.indexSecret=hex(32);
 // Converte os dados da versão anterior no próprio armazenamento.
 for(const x of [...members(db),db.bans]){
  x.ips=(x.ips||[]).slice().reverse().filter(Boolean).map(s=>ident(db,'ip',s));
  x.devs=(x.devs||[]).slice().reverse().filter(Boolean).map(s=>ident(db,'device',s))
 }
 db.tries=Object.fromEntries(Object.entries(db.tries).map(([k,v])=>[ident(db,'ip',k),v]));
 for(const k of Object.keys(db.sessions))db.expiry[k]=Date.now()+30*day
}
function denied(db,x,ip,dev,now){
 const id=String(x?.id||'');
 if(id===OWNER_ID)return false;
 if(live(db.blocks[id],now))return true;
 if(id===COOWNER_ID)return false;
 if(ip&&db.bans.ips.includes(ip)||dev&&db.bans.devs.includes(dev))return true;
 return Object.values(db.blocks).some(b=>live(b,now)&&((ip&&b.ips.includes(ip))||(dev&&b.devs.includes(dev))))
}
const deny=()=>fail(403,'Acesso suspenso. Você pode entrar com outra conta autorizada.','banned');
function revoke(db,pid){
 for(const [token,id] of Object.entries(db.sessions))if(String(id)===pid){delete db.sessions[token];delete db.expiry[token]}
}
function allowed(actor,role,target){
 return (role==='owner'||role==='coowner')&&actor!==target&&target!==OWNER_ID&&(target!==COOWNER_ID||role==='owner')
}
const sessionUser=(db,who)=>who.token&&(db.expiry[who.token]||Infinity)>Date.now()?db.users[db.sessions[who.token]]:null;
// Economia. O cliente nunca escolhe o valor de uma eliminação.
const prices={normal:0,water:50,fire:75};
const gemCount=u=>Number.isSafeInteger(u.gems)&&u.gems>=0?u.gems:0;
function inventory(u){
 const owned=Object.keys(prices).filter(k=>k==='normal'||Array.isArray(u.gloves)&&u.gloves.includes(k));
 return {gems:gemCount(u),owned,glove:owned.includes(u.glove)?u.glove:'normal',rev:u.gemRev||0}
}
function credit(u,n){
 const next=gemCount(u)+n;
 if(!Number.isSafeInteger(next)||next<0)fail(400,'Confira a quantidade de gemas.');
 u.gems=next;u.gemRev=(u.gemRev||0)+1
}
const validAmount=(n,min=1)=>Number.isSafeInteger(n)&&n>=min;
async function inGroup(u,store,now){
 if(!u.group)return false;
 const entry=await store.getWithMetadata('rooms/'+u.group,{type:'json'});
 if(entry?.data?.players?.some(s=>s.id===String(u.id)&&now-s.seen<=18000))return true;
 delete u.group;return false
}
const near=(a,b)=>a&&b&&['x','y','z'].every(k=>Number.isFinite(a[k])&&Number.isFinite(b[k]))&&
 Math.hypot(a.x-b.x,a.z-b.z)<4.25&&Math.abs(a.y-b.y)<2.5;
function scoreSolo(u,body,now){
 const run=u.solo,b=body.bot;
 if(u.group||!run||body.run!==run.key||now-run.at>3600000)fail(409,'Partida solo encerrada.');
 if(!Number.isInteger(b)||b<1||b>5)fail(400,'Alvo inválido.');
 if(run.dead.includes(b))return 0;
 if(body.action==='strike'){
  if(now-run.at<1750||now-(run.last||0)<1100||!near(body.a,body.b)||
     Math.hypot(body.a.x-body.b.x,body.a.z-body.b.z)>2.6||Math.abs(body.a.y-body.b.y)>1.31)
   fail(409,'Soco fora de alcance ou em recarga.');
  run.last=now;run.hits[b]=now;return 0
 }
 if(!run.hits[b]||now-run.hits[b]>5200||!['laser','void'].includes(body.reason))fail(409,'Eliminação sem soco recente.');
 run.dead.push(b);credit(u,5);return 5
}

// Um torneio público por vez. Os IDs iniciados em zero pertencem somente aos bots.
const human=id=>!!id&&id[0]!=='0';
function registered(c,id){
 if(!c||c.stage==='done')return false;
 if(c.stage==='lobby')return c.ids.includes(id);
 return !!pickMatch(c,id)||c.matches.some(m=>m.result?.includes(id))
}
const pickMatch=(c,id)=>c?.matches.find(m=>!m.result&&m.ids.includes(id)&&!m.seats[id].out);
function newRound(c,stage,groups,now){
 c.stage=stage;
 c.matches=groups.map((ids,i)=>{
  const seats={};
  for(const id of ids)seats[id]={frame:null,seq:0,seen:0,out:false,ko:0,hit:null};
  const driver=ids.find(human);
  const m={key:hex(10),stage,number:i,ids,driver,starts:now+5500,seed:randomInt(4294967296),seats,result:null};
  if(!driver){m.result=[ids[randomInt(ids.length)]];m.simulated=true}
  return m
 })
}
function eliminate(db,m,id,now,ko){
 const s=m.seats[id];
 if(s.out)return;
 s.out=true;s.died=now;
 s.frame={...(s.frame||{}),out:true};
 if(!ko||!s.hit||now-s.hit.at>4200)return;
 const killer=s.hit.from;
 m.seats[killer].ko++;
 if(human(killer)&&db.users[killer])credit(db.users[killer],5)
}
function advance(db,c,now){
 if(!c||c.stage==='lobby'||c.stage==='done')return;
 for(const m of c.matches){
  if(m.result)continue;
  const ids=m.ids,S=m.seats;
  for(const id of ids)if(human(id)&&(!db.users[id]||live(db.blocks[id],now)||now-Math.max(S[id].seen,m.starts)>18000)){S[id].drop=true;eliminate(db,m,id,now,false)}
  const alive=ids.filter(id=>!S[id].out),n=m.stage==='qualifier'?4:1;
  const controller=alive.find(human);
  if(!controller||alive.length<=n||now-m.starts>=120000){
   // Desempate por sobrevivência, eliminações, ondas e sorteio comum a todos.
   const order=ids.map(id=>({id,s:S[id],rank:randomInt(1000000)}));
   order.sort((a,b)=>(b.s.died??Infinity)-(a.s.died??Infinity)||b.s.ko-a.s.ko||
       (b.s.frame?.waves||0)-(a.s.frame?.waves||0)||a.rank-b.rank);
   m.result=order.slice(0,n).map(x=>x.id);
   m.simulated=!controller&&alive.length>n;
   if(m.stage!=='qualifier'&&!alive.length)m.result=[];
   if(m.stage==='qualifier'&&alive.length<n){
    for(let k=0;k<n;k++){
     const id=m.result[k];
     if(human(id)&&S[id].out&&S[id].drop){
      const sub='0000'+(20+k);c.people[sub]={id:sub,bot:true,name:'Reserva '+(k+1),skin:k+1,glove:'normal'};m.result[k]=sub
     }
    }
   }
  }else m.driver=controller
 }
 // Uma chave sem humanos é simulada imediatamente, sem criar prêmio para um bot.
 while(c.matches.length&&c.matches.every(m=>m.result)){
  const stage=c.stage,wins=c.matches.flatMap(m=>m.result);
  c.history.push(...c.matches.map(m=>({stage,number:m.number,ids:m.ids,result:m.result,simulated:!!m.simulated})));
  if(stage==='qualifier')newRound(c,'semi',[[wins[0],wins[3]],[wins[1],wins[2]]],now);
  else if(stage==='semi'&&wins.length===2)newRound(c,'final',[wins],now);
  else{
   c.stage='done';c.champ=wins[0]||'';c.matches=[];c.awarded=0;
   if(human(c.champ)&&db.users[c.champ]&&!live(db.blocks[c.champ],now)){
    const x=db.users[c.champ];
    c.awarded=Math.min(Number.MAX_SAFE_INTEGER-gemCount(x),c.prize);
    credit(x,c.awarded)
   }
   break
  }
 }
}
function ingest(db,m,id,body,now){
 const f=body.frame,S=m.seats,p=S[id];
 if(!p||p.out||!f||!Number.isSafeInteger(body.seq)||body.seq<=p.seq)return;
 p.seq=body.seq;p.seen=now;
 const incoming=[[id,f]];
 if(m.driver===id)for(const bot of m.ids)if(!human(bot)&&body.bots?.[bot])incoming.push([bot,body.bots[bot]]);
 for(const [key,data] of incoming){
  const s=S[key];if(s.out)continue;
  const old=s.frame,frame=pack(data,!!fixedRole(key));
  frame.waves=Math.trunc(num(data.waves,0,Math.max(0,now-m.starts)/500));
  s.frame=frame;s.seen=now;
  if(now<m.starts){frame.out=false;continue}
  const target=S[frame.hit];
  if(frame.swing>(old?.swing||0)&&target&&!target.out&&frame.hit!==key&&near(frame,target.frame)&&now-(s.hitAt||0)>1050){
   target.hit={from:key,at:now};s.hitAt=now
  }
 }
 for(const [key] of incoming)if(S[key].frame?.out)eliminate(db,m,key,now,true)
}
function cupView(c,actor){
 if(!c)return {cup:null};
 const {matches, ...cup}=c;
 cup.rounds=matches.map(({stage,number,ids,result,simulated})=>({stage,number,ids,result,simulated:!!simulated}));
 const m=pickMatch(c,actor);
 if(!m)return {cup};
 const {key,stage,number,driver,starts,seed}=m;
 const players=m.ids.map(id=>({...c.people[id],seen:m.seats[id].seen,frame:m.seats[id].frame,done:m.seats[id].out}));
 return {cup,match:{key,stage,number,driver,starts,seed,players,seq:m.seats[actor].seq}}
}
async function tournament(db,u,body,now,store){
 const actor=String(u.id),staff=fixedRole(actor),act=body.action;
 let c=db.cup;
 if(['cupCreate','cupStart','cupCancel'].includes(act)&&!staff)fail(403,'Somente OWNER e CO-OWNER podem organizar torneios.');
 advance(db,c,now);
 if(act==='cupCreate'){
  if(c&&c.stage!=='done')fail(409,'Já existe um torneio.');
  const title=normalize(body.title).replace(/[\p{Cc}\p{Cf}<>]/gu,'').trim().slice(0,28);
  if(!title||!validAmount(body.prize,0))fail(400,'Informe o nome e o prêmio em gemas inteiras.');
  db.cup=c={id:hex(10),title,prize:body.prize,host:actor,stage:'lobby',ids:[],people:{},history:[],matches:[]}
 }else if(act!=='cupStatus'){
  if(!c||c.id!==body.cup)fail(409,'Torneio atualizado. Confira a lista.');
  const lobby=c.stage==='lobby';
  if(act==='cupJoin'){
   if(!lobby||c.ids.length>=6&&!c.ids.includes(actor))fail(409,'Inscrições encerradas.');
   if(await inGroup(u,store,now))fail(409,'Saia da sala privada antes de participar.');
   if(!c.ids.includes(actor))c.ids.push(actor);
   c.people[actor]=view(u);delete u.solo
  }else if(act==='cupLeave'&&lobby){
   c.ids=c.ids.filter(id=>id!==actor);delete c.people[actor]
  }else if(act==='cupCancel'&&lobby){
   delete db.cup;return {cup:null}
  }else if(act==='cupStart'&&lobby){
   c.ids=c.ids.filter(id=>db.users[id]&&!live(db.blocks[id],now));
   if(!c.ids.length)fail(409,'Inscreva pelo menos um jogador.');
   for(const id of c.ids){delete db.users[id].solo;c.people[id]=view(db.users[id])}
   const names=['Bolt','Nina','Cosmo','Max','Luna','Pip'];
   while(c.ids.length<6){
    const i=c.ids.length,id='00000'+i;c.ids.push(id);
    c.people[id]={id,bot:true,name:names[i]+' · Bot',skin:(i+2)%8,glove:'normal'}
   }
   newRound(c,'qualifier',[[...c.ids]],now)
  }else if(act==='cupSync'||act==='cupForfeit'){
   const m=pickMatch(c,actor);
   if(m&&m.key===body.key){
    if(act==='cupForfeit'){
     m.seats[actor].drop=true;eliminate(db,m,actor,now,false)
    }else ingest(db,m,actor,body,now);
    advance(db,c,now)
   }
  }else fail(409,'A fase mudou. Confira a chave.')
 }
 return cupView(c,actor)
}

async function run(db,body,who,cookies,store){
 const {action}=body,now=Date.now(),ip=ident(db,'ip',who.ip),dev=ident(db,'device',who.dev);
 let u=sessionUser(db,who);
 function seen(x){
  if(ip)x.ips=[...new Set([ip,...(x.ips||[])])].slice(0,10);
  x.devs=[...new Set([dev,...(x.devs||[])])].slice(0,10);x.seen=now
 }
 function closeSession(){
  if(who.token){delete db.sessions[who.token];delete db.expiry[who.token]}
 }
 function start(x){
  closeSession();
  for(const [token,expires] of Object.entries(db.expiry))if(expires<=now){delete db.sessions[token];delete db.expiry[token]}
  const raw=hex(32),token=sha(raw);db.sessions[token]=String(x.id);db.expiry[token]=now+30*day;
  cookies.push(['sid',raw,30*86400]);seen(x);u=x
 }
 function reply(list=false){
  const role=roleOf(db,u);
  const value={me:view(u),role,moderation:2,build:40,wallet:inventory(u),enrolled:registered(db.cup,String(u.id))};
  if(list&&role){
   value.vega=db.helper||'';
   value.list=members(db).map(x=>{
    const block=db.blocks[x.id],banned=live(block,now);
    return {...view(x),gems:fixedRole(u.id)?gemCount(x):undefined,online:!banned&&now-x.seen<60000,banned,until:banned?block.until:0,
      reason:banned?block.reason:'',byDevice:banned&&!!block.devs.length,byIP:banned&&!!block.ips.length}
   }).sort((a,b)=>Number(b.online)-Number(a.online)||a.name.localeCompare(b.name,'pt-BR'))
  }
  return value
 }
 if(action==='signout'||action==='logout'){
  closeSession();cookies.push(['sid','',0]);return {signedOut:true}
 }
 if(action==='register'||action==='signin'){
  const bucket=ip||dev;
  for(const [k,t] of Object.entries(db.tries))if(now-t.at>900000)delete db.tries[k];
  const tries=db.tries[bucket];
  if(tries?.n>=10)fail(429,'Muitas tentativas. Aguarde 15 minutos.');
  const name=username(body.name),pass=typeof body.pass==='string'?body.pass:'';
  if(pass.length<6||pass.length>64)fail(400,'Use de 6 a 64 caracteres na senha.');
  const found=members(db).find(x=>normalize(x.name).toLowerCase()===name.toLowerCase());
  if(action==='register'){
   if(denied(db,null,ip,dev,now))deny();
   if(found)fail(409,'Esse nome já existe. Escolha outro ou entre na sua conta.');
   let id;
   do{id=String(randomInt(100000,1000000))}while(fixedRole(id)||db.users[id]||db.blocks[id]||id===db.helper);
   const salt=hex(16),hash=(await hashPass(pass,salt,32,{N:32768,r:8,p:3,maxmem:67108864})).toString('hex');
   db.users[id]={id,name,salt,hash,version:2,tag:'',skin:0,best:0,ips:[],devs:[],seen:0};start(db.users[id])
  }else{
   const options=found&&found.version!==2?{}:{N:32768,r:8,p:3,maxmem:67108864};
   const key=await hashPass(pass,found?.salt||hex(16),32,options);
   const expected=Buffer.from(found?.hash||'','hex');
   if(!found||key.length!==expected.length||!timingSafeEqual(key,expected)){
    db.tries[bucket]={n:(tries?.n||0)+1,at:now};
    return {error:'Nome ou senha incorretos.',status:401}
   }
   // O dono só é reconhecido depois de validar a senha da conta.
   if(denied(db,found,ip,dev,now))deny();
   start(found)
  }
  delete db.tries[bucket];return reply()
 }
 if(!u)fail(401,'Entre na sua conta.');
 if(denied(db,u,ip,dev,now))deny();
 if(String(u.id)!==String(db.sessions[who.token]))fail(401,'Entre novamente.');
 seen(u);
 const actor=String(u.id),role=roleOf(db,u);
 if(action==='current'){advance(db,db.cup,now);return reply()}
 const participating=()=>registered(db.cup,actor);
 if(action==='soloStart'){
  advance(db,db.cup,now);
  if(participating()||await inGroup(u,store,now))fail(409,'Saia do torneio ou da sala antes de jogar solo.');
  u.solo={key:hex(16),at:now,hits:{},dead:[]};return {...reply(),run:u.solo.key}
 }
 if(action==='strike'||action==='ko'){
  const earned=scoreSolo(u,body,now);return {...reply(),earned}
 }
 if(action==='glove'){
  const k=body.glove;
  if(typeof k!=='string'||!Object.hasOwn(prices,k))fail(400,'Luva inválida.');
  const w=inventory(u),owned=w.owned.includes(k);
  if(!owned&&body.buy!==true)fail(409,'Confirme a compra.');
  if(!owned&&w.gems<prices[k])fail(409,'Gemas insuficientes.');
  if(!owned)u.gloves=[...w.owned,k];
  if(!owned||w.glove!==k)credit(u,owned?0:-prices[k]);
  u.glove=k;return reply()
 }
 if(action==='donate'){
  if(!fixedRole(actor))fail(403,'Sem permissão para doar gemas.');
  const id=String(body.id??''),to=/^\d{6}$/.test(id)?db.users[id]:null;
  if(!to||!validAmount(body.amount)||!/^[a-f0-9]{32}$/.test(body.op||''))fail(400,'Confira a conta e a quantidade.');
  u.gifts??=[];
  if(!u.gifts.some(g=>g.op===body.op)){
   credit(to,body.amount);u.gifts.push({op:body.op,at:now,id,amount:body.amount});u.gifts=u.gifts.slice(-128)
  }
  return reply(true)
 }
 if(action.startsWith('cup')){
  const result=await tournament(db,u,body,now,store);
  return {...reply(),...result}
 }
 if(action==='skin'){u.skin=Math.min(7,Math.max(0,Math.trunc(body.skin)||0));return reply()}
 if(action==='best'){u.best=Math.max(u.best||0,Math.min(1e6,Math.trunc(body.best)||0));return reply()}
 if(action==='rename'){
  const n=username(body.name);
  if(members(db).some(x=>x!==u&&normalize(x.name).toLowerCase()===n.toLowerCase()))fail(409,'Esse nome já existe.');
  u.name=n;return reply()
 }
 if(!role)fail(403,'Sem permissão.');
 if(action==='list')return reply(true);
 if(action==='grant'&&body.id===''){
  if(role!=='owner')fail(403,'Somente o OWNER pode alterar o acesso.');
  db.helper='';return reply(true)
 }
 const id=String(body.id??''),x=/^\d{6}$/.test(id)?db.users[id]:null;
 if(!x||String(x.id)!==id)fail(404,'Conta não encontrada.');
 if(action==='ban'||action==='unban'){
  if(!allowed(actor,role,id))fail(403,'Esta conta é protegida.');
  if(action==='unban'){
   delete db.blocks[id]
  }else{
   if(live(db.blocks[id],now))fail(409,'A conta já está suspensa.');
   const hours=body.hours??24;
   if(![1,24,168,0].includes(hours))fail(400,'Duração inválida.');
   const reason=String(body.reason||'').replace(/[\p{Cc}\p{Cf}<>]/gu,'').trim().slice(0,90);
   const protectedAccounts=members(db).filter(y=>String(y.id)!==id&&(fixedRole(y.id)||String(y.id)===actor));
   const exclusive=key=>(x[key]||[]).slice(0,1).filter(v=>v&&!protectedAccounts.some(y=>y[key]?.includes(v)));
   db.blocks[id]={by:actor,when:now,until:hours?now+hours*3600000:0,reason,
    ips:body.ip===false?[]:exclusive('ips'),devs:body.device===false?[]:exclusive('devs')};
   if(db.helper===id)db.helper='';
   x.seen=0;revoke(db,id)
  }
 }else if(action==='tag'){
  if(fixedRole(id))fail(403,'As tags OWNER e CO-OWNER são fixas.');
  if(!['','red','goat','pro'].includes(body.tag))fail(400,'Tag inválida.');
  x.tag=body.tag
 }else if(action==='grant'){
  if(role!=='owner'||fixedRole(id)||live(db.blocks[id],now)||x.name.trim().toLowerCase()!=='vega')fail(403,'Sem permissão para conceder este acesso.');
  db.helper=id
 }else fail(400,'Ação inválida.');
 return reply(true)
}

// Cada sala tem seu próprio registro. Os quadros da partida não alteram o cadastro.
const codeChars='ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const num=(n,l,h)=>Math.max(l,Math.min(h,Number.isFinite(n)?n:0));
function pack(f,admin){
 const r={};
 for(const [key,n] of Object.entries({x:18,y:24,z:26,vx:30,vy:35,vz:30,yaw:9999,rag:1.55,punch:.4,dive:.57,ground:10,land:.2,phase:99,roll:9,tilt:9,belly:.7,kick:.34,rising:.36,groove:33,aim:9999})){
  r[key]=Math.round(num(f[key],-n,n)*1000)/1000
 }
 r.bomb=!!(admin&&f.bomb);r.dance=!!f.dance;r.up=!!f.up;r.out=!!f.out;r.laser=!!f.laser;
 if(r.laser&&r.out&&Array.isArray(f.pose)&&f.pose.length===78){
  r.pose=f.pose.map((v,i)=>Math.round(num(v,i<3?-16000:i<6?6000:-10000,i<6?16000:10000)))
 }
 r.breaks=Array.isArray(f.breaks)?f.breaks.filter(t=>Number.isSafeInteger(t)&&t>=0&&t<1e8).slice(-42):[];
 r.hit=typeof f.hit==='string'&&/^\d{6}$/.test(f.hit)?f.hit:'';
 r.swing=Math.floor(num(f.swing,0,1000000));
 return r
}
async function roomAction(store,db,body,who){
 const u=sessionUser(db,who);
 if(!u)fail(401,'Entre novamente.');
 if(denied(db,u,ident(db,'ip',who.ip),ident(db,'device',who.dev),Date.now()))deny();
 const id=String(u.id),{action}=body;
 for(let attempt=0;attempt<8;attempt++){
  const now=Date.now(),isNew=action==='create';
  const code=isNew?Array.from({length:6},()=>codeChars[randomInt(codeChars.length)]).join(''):String(body.code||'').trim().toUpperCase();
  if(!/^[A-Z2-9]{6}$/.test(code))fail(400,'Digite o código da sala.');
  const key='rooms/'+code;
  const prior=isNew?null:await store.getWithMetadata(key,{type:'json'});
  if(!isNew&&!prior?.data)fail(410,'Sala encerrada.');
  const r=prior?.data||{code,host:id,round:0,starts:0,seed:0,players:[]};
  r.players=r.players.filter(p=>p.seen>=now-18000&&db.users[p.id]&&!live(db.blocks[p.id],now));
  let p=r.players.find(p=>p.id===id);
  if(action==='leave'){
   if(!p)return {left:true};
   r.players=r.players.filter(p=>p.id!==id)
  }else{
   if(action==='join'&&!r.players.length)fail(410,'Sala encerrada.');
   if(!p){
    if(!isNew&&action!=='join')fail(410,'Você saiu da sala.');
    if(r.starts||r.players.length>=6)fail(409,'Sala cheia ou em jogo.');
    p={id,seen:now,seq:0,frame:null,done:false};r.players.push(p)
   }
   p.seen=now
  }
  if(!r.players.some(p=>p.id===r.host))r.host=r.players[0]?.id||'';
  if(action==='start'){
   if(id!==r.host||r.starts||r.players.length<2||r.round!==body.round)fail(409,'Aguarde o líder e pelo menos dois jogadores.');
   r.winner='';r.starts=now+3200;r.seed=randomInt(4294967296);r.round++;
   for(const seat of r.players)Object.assign(seat,{seq:0,frame:null,done:false});
  }
  if(action==='sync'&&r.starts&&body.round===r.round&&body.frame&&!p.done&&Number.isSafeInteger(body.seq)&&body.seq>p.seq){
   p.frame=pack(body.frame,!!roleOf(db,u));p.seq=body.seq;p.done=!!p.frame.out
  }
  if(r.starts&&r.players.filter(p=>!p.done).length<2){
   const last=r.players.find(p=>!p.done);r.winner=last?.id||'';
   r.starts=0;for(const seat of r.players)seat.done=true
  }
  const saved=await store.setJSON(key,r,prior?{onlyIfMatch:prior.etag}:{onlyIfNew:true});
  if(!saved.modified){await new Promise(r=>setTimeout(r,randomInt(8,34)));continue}
  if(action==='leave')return {left:true};
  const {players,...room}=r;
  return {room,players:players.map(s=>({...view(db.users[s.id]),seen:s.seen,frame:s.frame,done:s.done}))}
 }
 fail(503,'Sala ocupada. Tente de novo.')
}
export default async (req,context)=>{
 const cookies=[];
 const send=(data,status=200,write=true)=>{
  const h=new Headers({'Content-Type':'application/json; charset=utf-8','Cache-Control':'no-store','X-Content-Type-Options':'nosniff'});
  if(write)for(const [k,v,age] of cookies)h.append('Set-Cookie',k+'='+v+'; Path=/; Max-Age='+age+'; HttpOnly; Secure; SameSite=Strict');
  return new Response(JSON.stringify({...data,now:Date.now()}),{status,headers:h})
 };
 try{
  if(req.method!=='POST')fail(405,'Use POST.');
  if(req.headers.get('x-tumble')!=='11'||req.headers.get('sec-fetch-site')==='cross-site')fail(403,'Origem inválida.');
  const text=await req.text();if(text.length>15000)fail(413,'Pedido muito grande.');
  let body;try{body=JSON.parse(text)}catch{fail(400,'Pedido inválido.')}
  if(!body||typeof body.action!=='string')fail(400,'Ação inválida.');
  const jar=Object.fromEntries((req.headers.get('cookie')||'').split(/;\s*/).map(c=>c.split('=')));
  const dev=/^[a-f0-9]{32}$/.test(jar.dev)?jar.dev:hex(16);
  if(dev!==jar.dev)cookies.push(['dev',dev,63072000]);
  const who={ip:isIP(context?.ip||'')?context.ip:'',dev,token:/^[a-f0-9]{64}$/.test(jar.sid)?sha(jar.sid):''};
  const store=getStore({name:'tumble-v2',consistency:'strong'});
  const base=cookies.length;
  let groupReply;
  for(let i=0;i<12;i++){
   cookies.length=base;
   const old=await store.getWithMetadata('db',{type:'json'});
   const db=old?.data||initial();prepare(db);
   let out;
   if(['create','join','start','sync','leave'].includes(body.action)){
    const player=sessionUser(db,who);
    if(!player)fail(401,'Entre na sua conta.');
    if(body.action!=='leave'){
     const id=String(player.id),c=db.cup;
     if(registered(c,id))fail(409,'Saia do torneio para jogar em grupo.');
     if(body.action==='sync'||body.action==='start'){
      if(player.group!==body.code)fail(410,'Entre novamente na sala.');
      return send(await roomAction(store,db,body,who))
     }
    }
    if(!groupReply)groupReply=await roomAction(store,db,body,who);
    if(groupReply.left){if(player.group===body.code)delete player.group}
    else{player.group=groupReply.room.code;delete player.solo}
    out=groupReply
   }else{
    const check=body.action==='cupStatus'&&old?.data?.indexSecret,prior=check&&JSON.stringify(db.cup);
    out=await run(db,body,who,cookies,store);
    if(check&&JSON.stringify(db.cup)===prior)return send(out)
   }
   const w=await store.setJSON('db',db,old?{onlyIfMatch:old.etag}:{onlyIfNew:true});
   if(w.modified)return send(out,out.status||200);
   await new Promise(r=>setTimeout(r,randomInt(4,18)*(i+1)))
  }
  fail(503,'Servidor ocupado. Tente novamente.')
 }catch(e){
  if(e.expose)return send({error:e.message,code:e.code},e.status,false);
  return send({error:'O servidor não conseguiu concluir o pedido. Tente novamente.'},500,false)
 }
};
