// Exercise the offline supplement's actual script and listeners using plain Node.
// This records SVG output and checks values. It does not emulate browser layout.
import fs from 'node:fs';
import path from 'node:path';
import vm from 'node:vm';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';

const root=fileURLToPath(new URL('../',import.meta.url));
const read=f=>fs.readFileSync(path.join(root,f),'utf8');
const json=f=>JSON.parse(read('runs/'+f+'.json'));
const hosted=process.argv.includes('--site');
const doc=read(hosted?'work/site/quantum-magnet/index.html':'demo/index.html');
const scripts=[...doc.matchAll(/<script>([\s\S]*?)<\/script>/g)];
assert.equal(scripts.length,1);
if(hosted)assert.equal(scripts[0][1],read("demo/index.html").split("<script>")[1].split("</script>")[0]);
else assert(!/https?:\/\//i.test(doc));
const directory=path.join(root,'work/demo-checks');
fs.mkdirSync(directory,{recursive:true});
const tags=[...doc.matchAll(/<(input|svg|output|button|select|section|canvas|div|span|p|b|figcaption|tbody)\b([^>]*)>/g)];
const nodes={},pages=[],buttons=[];
function field(t,name){return t.match(new RegExp('\\b'+name+'="([^"]*)"'))?.[1];}
for(const [,tag,t] of tags){
 const id=field(t,'id');
 const el={id,tag,original:t,hidden:/\bhidden\b/.test(t),value:field(t,'value')||'',innerHTML:'',textContent:'',
           dataset:{page:field(t,'data-page')},setAttribute(k,v){this[k]=v;},setPointerCapture(){}};
 if(tag==='canvas'){
  const c={pixels:Array(4096),fillRect(x,y,w,h){assert.equal(w*h,1);this.pixels[y*64+x]=this.fillStyle;}};
  el.getContext=()=>c;
 }
 if(id){assert(!(id in nodes),id);nodes[id]=el;}
 if(tag==='section')pages.push(el);
 if(el.dataset.page)buttons.push(el);
}
const document={getElementById(key){assert(key in nodes,key);return nodes[key];},
 querySelectorAll(q){if(q==='section')return pages;if(q==='nav button')return buttons;throw Error(q);}};
let handle;
const location={hash:"#view=address"},events={};
const ctx=vm.createContext({document,location,window:{addEventListener(key,fn){events[key]=fn;}},setInterval(fn){handle=fn;return 9;},clearInterval(){handle=null;}});
const run=source=>vm.runInContext(source,ctx,{timeout:120000});
run(scripts[0][1]);
assert.equal(pages.length,10);assert.equal(buttons.length,10);
assert.equal(pages.filter(x=>!x.hidden)[0].id,"address");
for(const key of ["","#view=absent","#view=match","#view=slabs","#view=path"]){
 location.hash=key;events.hashchange();
 assert.equal(pages.filter(x=>!x.hidden)[0].id,key.endsWith("path")?"path":key.endsWith("slabs")?"slabs":"match");
}
function select(index){
 buttons[index].onclick();
 assert.equal(location.hash,"#view="+buttons[index].dataset.page);
 assert.equal(buttons[index]['aria-pressed'],'true');
 assert.deepEqual(pages.filter(x=>!x.hidden).map(x=>x.id),[buttons[index].dataset.page]);
}
function set(id,value){const o=nodes[id];o.value=String(value);(o.oninput||o.onchange)();}
function snapshot(id,name=id){
 const o=nodes[id],box=o.viewBox||field(o.original,'viewBox'),[, ,w,h]=box.split(' ');
 const source='<svg xmlns="http://www.w3.org/2000/svg" width="'+w+'" height="'+h+'" viewBox="'+box+'"><style>text{font-family:Georgia,serif;font-size:16px;fill:#202020}text.tick{font:13px Arial,sans-serif}text.sub{font-size:14px;fill:#505050}</style><rect width="'+(id.startsWith("contact")||name.endsWith("Narrow")?w:"100%")+'" height="'+(id.startsWith("contact")||name.endsWith("Narrow")?h:"100%")+'" fill="white"/>'+o.innerHTML+'</svg>';
 assert(!/NaN|Infinity|undefined/.test(source));assert(source.length>500);
 fs.writeFileSync(path.join(directory,name+'.svg'),source);
}
select(0);snapshot('screen');
const filled=()=>nodes.screen.innerHTML.match(/fill="#101010"/g)?.length||0;
let strips=0;
for(const beta of [.2,1.2,3]){
 set('beta',beta);
 for(const h of [2,7,10,18]){
  set('height',h);
  const total=filled();
  for(const cut of [0,1,12,31,32]){set('cut',cut);assert.equal(filled(),total);strips++;}
  const previous=nodes.screen.innerHTML;
  nodes.newStrip.onclick();assert.notEqual(nodes.screen.innerHTML,previous);
 }
}
assert(run('Array.from({length:18},(_,n)=>[0,1].every(b=>column(n+1,.17,b,stream(n+1)).reduce((a,b)=>a^b,0)===b)).every(Boolean)'));
select(1);snapshot('projection');snapshot('history');
let steps=0;
for(const r of json('haah').torus.filter(v=>v.trace)){
 set('size',r.L);
 assert.equal(nodes.pathPeak.textContent,r.trace.peak);
 assert.equal(nodes.pathCost.textContent,r.trace.peak);
 nodes.start.onclick();assert.equal(nodes.pathWeight.textContent,0);
 nodes.finish.onclick();assert.equal(nodes.pathWeight.textContent,r.trace.weight);
 assert.equal(nodes.pathCost.textContent,0);
 assert.equal(nodes.pathResult.textContent,'Logical error');
 nodes.peak.onclick();assert.equal(nodes.pathCost.textContent,r.trace.peak);
 steps+=r.trace.sequence.length;
}
set('size',3);nodes.start.onclick();nodes.play.onclick();
for(let i=0;i<500&&handle;i++)handle();
assert(!handle);assert.equal(nodes.pathResult.textContent,'Logical error');
const view=nodes.projection.innerHTML;
nodes.projection.onpointerdown({clientX:143,pointerId:0});
nodes.projection.onpointermove({clientX:180});nodes.projection.onlostpointercapture();
assert.notEqual(nodes.projection.innerHTML,view);
select(2);
let frames=0;
for(const [i,r] of json('tapes').images.entries()){
 set('betaT',i);
 for(const [j,f] of r.frames.entries()){
   set('sweep',j);
   assert.equal(nodes.damage.getContext().pixels.filter(p=>p==='black').length,f.wrong);
   const initial=nodes.target.getContext().pixels,now=nodes.current.getContext().pixels;
   assert.equal(now.filter((p,k)=>p!==initial[k]).length,f.wrong);
   frames++;
 }
}
select(3);snapshot('fidelity');
assert.equal(nodes.fe.textContent,'0.992586');
const domain=json('compact');
const g=domain.curves.find(row=>row.name==='tetra');
let discrepancy=0,points=0;
for(const row of g.scans)for(const [i,t] of domain.times.entries()){
 const f=run('faces('+row.betaJ+','+t+')');
 discrepancy=Math.max(discrepancy,Math.abs(f-row.Fe[i]));points++;
}
for(const s of json('exchange').scans)for(const row of s.records)for(const [i,t] of s.times.entries()){
 const v=run('exchange('+row.budget*s.scale+','+t+')');
 discrepancy=Math.max(discrepancy,Math.abs(v-row.Fe[i]));points++;
}
assert(discrepancy<5.e-13);
for(const B of [0,4.25,16,30])for(const n of [-2,0,1,7]){
 set('cold',B);set('duration',n);
 assert(!/NaN|undefined|Infinity/.test(nodes.fidelity.innerHTML));
 assert(Number(nodes.fe.textContent)>=.25&&Number(nodes.fe.textContent)<=1);
}
nodes.reset.onclick();assert.equal(nodes.fe.textContent,'0.992586');
assert(nodes.scores.innerHTML.includes('575.61'));
select(4);
assert.equal(nodes.totalCuts.textContent,'6 of 12');
snapshot('damageGraph');
nodes.punch.onclick();assert.equal(nodes.totalCuts.textContent,'0 of 12');
nodes.clean.onclick();assert.equal(nodes.totalCuts.textContent,'12 of 12');
set('depth',9);nodes.damageGraph.onclick({target:{dataset:{cell:"86"}}});
assert.equal(nodes.totalCuts.textContent,'11 of 12');
nodes.damageGraph.onkeydown({key:' ',preventDefault(){}});
assert.equal(nodes.totalCuts.textContent,'12 of 12');
nodes.recover.onclick();assert.equal(nodes.totalCuts.textContent,'6 of 12');
assert.equal(nodes.cutLevel.textContent,'3 / 6');
const analyze=run('analyze');
const maskCount=(()=>{
 let total=0;
 for(let mask=0;mask<4096;mask++){
  const damaged=Array.from({length:4},(_,r)=>Array.from({length:3},(_,i)=>!!(mask&(1<<(3*r+i)))));
  const {d,n,path}=analyze(damaged);
  if(path.reduce((q,i,j)=>q+Number(!damaged[j][i]),0)!==n)throw Error("wrong minimum");
  for(let p=0;p<81;p++){
   let levels=0;
   for(let j=0;j<4;j++){
    const i=Math.floor(p/3**j)%3;
    if(!damaged[j][i])levels|=1<<d[j][i];
   }
   for(let i=1;i<=n;i++)if(!(levels&(1<<i)))throw Error("cut missed");
   total++;
  }
 }
 return total;
})();
assert.equal(maskCount,331776);
select(5);
snapshot('twoTests');
const scorePairs=json('criterion').matched;
let comparisons=0;
for(let k=0;k<8;k++){
 set('matchIndex',k);
 const [a,b]=scorePairs.slice(2*k,2*k+2);
 assert.equal(nodes.matchTemp.textContent,a.betaJ);
 for(const r of [a,b]){
  assert(nodes.matchRows.innerHTML.includes(r.input_readout_at_40.toFixed(6)));
  assert(nodes.matchRows.innerHTML.includes(r.erasure_witness.toFixed(6)));
  assert.equal(r.rank,r.spectrum.filter(s=>s<=.001).length);
 }
 assert(Math.abs(run('faces('+b.betaJ+',40)')-b.input_readout_at_40)<1.e-11);
 assert(!/NaN|Infinity|undefined/.test(nodes.twoTests.innerHTML));
 comparisons++;
}
set('matchIndex',5);assert.equal(nodes.matchRatio.textContent,'552.3 ×');
select(6);
snapshot('biasChart');
const paired=json('reversal').rows.filter(r=>r.group==='paired');
let fieldSamples=0;
for(let n=0;n<paired.length/3;n++){
 set('reversalSet',n);
 for(let j=0;j<16;j++){
  set('reversalIndex',j);
  for(const r of paired.slice(3*n,3*n+3)){
   const [t,up]=r.samples[j];
   assert.equal(nodes.reversalTime.textContent,t);
   assert(nodes.reversalRows.innerHTML.includes((100*up/r.L**2).toFixed(3)+'%'));
   fieldSamples++;
  }
  assert(!/NaN|Infinity|undefined/.test(nodes.biasChart.innerHTML));
 }
}
assert.equal(fieldSamples,240);
assert(nodes.reversalRows.innerHTML.includes('4.416%'));
select(7);
snapshot('slabDrawing');
const histories=json('layers'), panelRows=histories.rows.filter(x=>x.group==='paired');
const observed=panelRows.filter(x=>x.seed===727181&&x.beta===.5);
let panels=0,slicePixels=0;
assert.equal(observed.length,7);
for(const [index,model] of observed.entries()){
 set('slabSize',index);
 for(const beta of [.5,.55]){
  set('slabTemp',beta);
  const rows=panelRows.filter(x=>x.L===model.L&&x.r===model.r&&x.beta===beta);
  for(let j=0;j<16;j++){
   set('slabStep',j);
   const drawing=nodes.slabDrawing.innerHTML;
   assert.equal(nodes.slabTime.textContent,histories.times[j]);
   assert(!/NaN|undefined|Infinity/.test(drawing));
   const cubes=Array.from(drawing.matchAll(/<g [^>]*shape-rendering="crispEdges"[^>]*>(.*?)<\/g>/g));
   assert.equal(cubes.length,3);
   for(const i of [1,2]){
    const expected=rows.reduce((s,r)=>s+Math.abs(r.frames[j][i][0]),0)/(rows.length*model.L**3);
    assert(nodes.slabRows.innerHTML.includes(expected.toFixed(3)));
    const rebuilt=Array(model.L**2).fill("0");
    for(const m of cubes[i][1].matchAll(/M(\d+) (\d+)h(\d+)v1h-(\d+)Z/g)){
     const k=Number(m[1])+Number(m[2])*model.L;
     assert.equal(m[3],m[4]);
     rebuilt.fill("1",k,k+Number(m[3]));
    }
    assert.equal(rebuilt.join(""),rows[0].frames[j][i][3]);
    slicePixels+=rebuilt.length;
   }
   panels++;
  }
 }
}
assert.equal(panels,224);
select(8);
snapshot('portDrawing');
let addressTests=0;
for(const row of json('address').finite){
 set('portSize',row.b);assert.equal(nodes.portBits.textContent,row.b);
 assert(nodes.portSummary.textContent.includes(row.n.toLocaleString('en-US')));
 for(const t of [0,.1/row.b**2,row.lower90,row.upper90,.1]){
  const [a,b,c,d]=run("portModel(portRow()).evaluate("+t+")");
  assert(a>0.25&&a<=Math.min(b,c)+1e-12&&Math.min(b,c)<=d+1e-12);
  assert(Math.abs(d-(1+3*Math.exp(-t))/4)<1e-12);
  if(t===.1/row.b**2)[a,b,c].forEach((x,i)=>assert(Math.abs(x-row.example[i])<1e-12));
  if(t===row.lower90)assert(Math.abs(a-.9)<1e-12);
  if(t===row.upper90)assert(Math.abs(Math.min(b,c)-.9)<1e-12);
  if(t>0){
   set('portTime',Math.log10(t));
   for(const x of [a,Math.min(b,c),d])assert(nodes.portRows.innerHTML.includes(x.toFixed(6)));
  }
  assert(!/NaN|undefined|Infinity/.test(nodes.portDrawing.innerHTML));addressTests++;
 }
 nodes.portCross.onclick();
 assert(Math.abs(Math.log10(row.lower90)-Number(nodes.portTime.value))<=.0051);
 for(const [, [a,b,c,d]] of run("portModel(portRow()).curve")){
  assert(.25<=a&&a<=Math.min(b,c)+1e-12&&Math.min(b,c)<=d+1e-12);
  addressTests++;
 }
}
const lost=fs.readFileSync(path.join(directory,'portDrawing.svg'),'utf8')
 .replace('<style>', '<title>Survival of a Bell pair with a thermal address</title><desc>Each control and data spin resets independently. The optimal time to 90 percent shrinks as the inverse square of the address length for this encoding.</desc><style>');
const portFile=path.join(root,'demo/address.svg');
if(process.argv.includes('--write-figure'))fs.writeFileSync(portFile,lost+'\n');
else assert.equal(fs.readFileSync(portFile,'utf8'),lost+'\n');
const patterned=fs.readFileSync(path.join(directory,'slabDrawing.svg'),'utf8')
 .replace('<style>', '<title>Reversal in alternating slabs</title><desc>Side 48, slab width twelve, beta 0.50. The opposed sample loses most of its staggered magnetization by time 192. The baseline remains ordered.</desc><style>');
const plot=path.join(root,'demo/slabs.svg');
if(process.argv.includes('--write-figure'))fs.writeFileSync(plot,patterned+'\n');
else assert.equal(fs.readFileSync(plot,'utf8'),patterned+'\n');
const preview=fs.readFileSync(path.join(directory,'twoTests.svg'),'utf8')
 .replace('<style>', '<title>Four spins under the same thermal rule</title><desc>Eight inverse temperatures. At beta J of 16 the Ising ring relaxes about 552 times more slowly than the tetrahedron. The specified readouts recover Bell overlaps of 0.499996 and 0.992586 respectively at time 40.</desc><style>');
const figure=path.join(root,'demo/comparison.svg');
if(process.argv.includes('--write-figure'))fs.writeFileSync(figure,preview+'\n');
else assert.equal(fs.readFileSync(figure,'utf8'),preview+'\n','Rebuild demo/comparison.svg with --write-figure');
select(9);
let contactTests=0,contactPairs=0;
const thermal=json('decoding');
const corner=run('data.contact');
assert.equal(corner.sites.length,48);
assert.deepEqual(Array.from(corner.sites[0]),[27,2]);
const locations=new Set(corner.sites.map(a=>a.join(',')));
for(const [x,u] of corner.bands[0])for(const [y,v] of corner.bands[1]){
 for(const k of [0,2])for(const l of [0,2])assert.equal(locations.has([x+k,y+l].join(',')),u!==v);
}
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(const flip of [1,2,3]){
 set('contactX',i);set('contactZ',j);set('contactFlip',flip);
 const cell=corner.cells[i][j];
 assert(nodes.contactMap.innerHTML.includes("share 834 and "+cell));
 assert.equal((nodes.contactMap.innerHTML.match(/− [XZ]/g)||[]).length,flip===3?6:3);
 assert.equal(nodes.contactPair.textContent.split(" "+cell).length,3);
 contactPairs++;
}
set('contactX',0);set('contactZ',0);set('contactFlip',1);
snapshot('contactMap');
for(const s of [2,3,4])for(const budget of [0,1])for(const r of [0,1])for(let t=0;t<5;t++){
 set('contactS',s);set('contactBudget',budget);set('contactRead',r);set('contactTime',t);
 let rows="";
 for(const d of thermal.devices){
  const b=d.model==='toric'&&budget?1.5*s:s;
  const arm=d.series.find(a=>a.beta_delta_log2===b);
  const scores=[0,0,0,0];
  for(const j of arm.points[t].outcomes)scores[(parseInt(j,16)>>(r?0:2))&3]++;
  const name={folded:'Folded',reversed:'Reversed',all_plus:'All plus',toric:'Toric'}[d.model];
  rows+='<tr><td>'+name+'</td><td>'+(scores[1]+scores[3])+'</td><td>'+(scores[2]+scores[3])+'</td></tr>';
  assert(nodes.contactChart.innerHTML.includes((scores[0]/thermal.trials).toFixed(3)));
  if(d.model==='folded')assert.equal(nodes.contactCount.textContent,scores[0]+' / '+thermal.trials);
  const z=1.959963984540054;
  for(const p of run("interval("+scores[0]+",512)")){
   assert(Math.abs((p-scores[0]/512)**2-z*z*p*(1-p)/512)<1e-14);
  }
  contactTests++;
 }
 assert.equal(nodes.contactRows.innerHTML,rows);
 assert(!/NaN|undefined|Infinity/.test(nodes.contactChart.innerHTML));
}
assert.equal(contactTests,240);
set('contactS',2);set('contactBudget',0);set('contactRead',1);set('contactTime',1);
snapshot("contactChart");
run("window.matchMedia=()=>({matches:true})");events.resize();
assert.equal(nodes.contactMap.viewBox,"0 0 396 770");
assert.equal(nodes.twoTests.viewBox,"0 0 450 708");
assert.equal(nodes.contactChart.viewBox,"0 0 362 302");
snapshot("twoTests","comparisonNarrow");snapshot("contactMap","contactNarrow");
snapshot("contactChart","scoresNarrow");
run("window.matchMedia=()=>({matches:false})");events.resize();
assert.equal(nodes.contactMap.viewBox,"0 0 840 382");
assert.equal(nodes.twoTests.viewBox,"0 0 900 362");
const diagram=fs.readFileSync(path.join(directory,'contactMap.svg'),'utf8')
 .replace('<style>', '<title>Forty-eight junctions in a grid with 17,244 qubits</title><desc>Top view of the two-level construction. Every X row and Z column on the right includes qubit 834. Every intersecting pair shares two qubits. The minus signs show a physical X flip on 834.</desc><style>');
const contactFile=path.join(root,'demo/contact.svg');
if(process.argv.includes('--write-figure'))fs.writeFileSync(contactFile,diagram+'\n');
else assert.equal(fs.readFileSync(contactFile,'utf8'),diagram+'\n','Rebuild demo/contact.svg with --write-figure');
select(0);
const results={scope:'Node script, simulated controls and vector output. No browser layout test.',strips,steps,frames,points,discrepancy,cutPaths:maskCount,comparisons,fieldSamples,panels,slicePixels,addressTests,contactTests,contactPairs};
console.log(results);
fs.writeFileSync(path.join(root,'runs/demo.json'),JSON.stringify(results,null,2)+'\n');
