/* Exercise the shipped script and its real meshes using a small DOM adapter.
   This checks drawing, event handlers and topology. It is not a browser test. */
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const {createCanvas}=require('@napi-rs/canvas');
const atlasPath=process.argv.slice(2).find(x=>x!=='--clock-only');
const html=fs.readFileSync(atlasPath||'visual/Kelvin-Atlas.html','utf8');
assert(!html.includes('/*STUDIO*/')&&!html.includes('/*LAYER_DATA*/'));
assert(!/(?:src|action)="https?:/.test(html));
if (!atlasPath) assert(!/href="https?:/.test(html));
const js=html.match(/<script>([^]*?)<\/script>/)[1];
const code=new vm.Script(js+'\n;({cfg,scene,payload,layerModel,showData,regionData,probe,wheelData,clockData,clockProbe})');
const el={},listeners={},nav=[],chart=[];
let W=580,H=400,t0=100,called=0,update,download;
class Elem {
 constructor(id){this.id=id;this.dataset={};this.inner='';this.style={};this.previousElementSibling={};this.handlers={}}
 get innerHTML(){return this.inner}set innerHTML(v){this.inner=v;read(v,false)}
 setAttribute(a,x){this[a]=String(x)}
 hasAttribute(k){return k.startsWith('data-')&&Object.hasOwn(this.dataset,k.slice(5))}
 closest(n){return n==='button'?this:null}
 getBoundingClientRect(){return {left:0,top:0,width:W,height:H}}
 addEventListener(k,v){this.handlers[k]=v}
 setPointerCapture(){}
 showModal(){this.open=true} close(){this.open=false}focus(){}
}
function read(s,b){
 for(let [,tag] of s.matchAll(/<([a-z][^>]*?)>/gi)){
   const id=tag.match(/\bid="([\w-]+)"/)?.[1];
   if(id&&!el[id])el[id]=new Elem(id);
   if(b&&tag.includes('data-tab=')){let e=new Elem('');e.dataset.tab=tag.match(/data-tab="(\w+)"/)[1];nav.push(e)}
   if(tag.startsWith('g data-tune=')){let e=new Elem('');e.dataset.tune=tag.match(/data-tune="(\d+)"/)[1];chart.push(e)}
 }
}
read(html.split('<script')[0],true);
for(let [,id,str] of html.matchAll(/<script id="(\w+)" type="application\/json">([^]*?)<\/script>/g)){
 el[id]=new Elem(id);el[id].textContent=str
}
const canvas=createCanvas(W,H),can=el.atlas=canvas;
const context2d=canvas.getContext('2d');
can.getContext=n=>n==='2d'?context2d:null;
can.getBoundingClientRect=Elem.prototype.getBoundingClientRect;
can.handlers={};can.addEventListener=Elem.prototype.addEventListener;can.setPointerCapture=()=>{};
const document={
 querySelector:k=>k.startsWith('[data-toggle')?new Elem(''):el[k.slice(1)]||null,
 querySelectorAll:s=>s==='nav button'?nav:chart,
 addEventListener:(k,l)=>listeners[k]=l,
 createElement:t=>t==='canvas'?createCanvas(W,H):{click(){called++;download=this}}
};
let ctx=vm.createContext({document,console,atob,performance:{now:()=>t0},devicePixelRatio:1,innerWidth:950,
 requestAnimationFrame:f=>{update=f;return 33},scrollTo:()=>{},ResizeObserver:class{constructor(fn){this.f=fn}observe(){this.f()}}});
const app=code.runInContext(ctx);
function click(tab){nav.find(k=>k.dataset.tab===tab).onclick()}
function set(k,v){const e=new Elem('');e.dataset[k]=String(v);el.side.handlers.click({target:e})}
function input(k,v){el[k].oninput({target:{value:v}})}
function frame(){const a=app.scene.a;assert(a.P.every(Number.isFinite)&&a.ix.every(j=>j<a.Y.length));return a.cells.length}
function checkClock(){
 const {clockData,clockProbe}=app;
 const scales=[];
 for(const [mode,file] of [['free','free.txt'],['balanced','allocation.txt'],['fixed',null]]){
   el['clock-'+mode].onclick();
   const grid=clockData[mode];
   assert.equal(grid.length,50);
   if(file){
     const path=require('node:path').join(__dirname,'../investigations/transportclock',file);
     const original=fs.readFileSync(path,'utf8').trim().split(/\s+/).map(Number);
     assert.deepEqual([...grid.flat()],original);
   }else assert(grid.flat().every(x=>x===20000000));
   assert.equal(el['clock-'+mode]['aria-pressed'],'true');
   assert.equal((el.clockTiles.innerHTML.match(/M\d+ \d+h1v1h-1Z/g)||[]).length,2500);
   assert.equal(el.clockCost.textContent.includes('radial transport cost'),mode==='free');
   for(let i=0;i<50;i++){
     const row=grid[i];
     assert(row.length===50&&row.every(x=>Number.isInteger(x)&&x>0));
     assert.equal(row.reduce((x,y)=>x+y),1000000000);
     input('clockTime',i+1);
     assert.equal(row[clockProbe.radius],Math.max(...row));
     const share=Math.max(...row)/1e7;
     assert(el.clockShare.innerHTML.includes(share.toFixed(2)+'%'));
     if(mode==='free')scales.push(el.clockScale.textContent);
     else assert.equal(el.clockScale.textContent,scales[i]);
     assert(!/NaN|Infinity|undefined/.test(el.clockBars.innerHTML));
   }
   assert.equal(el.clockTimeValue.textContent,'≥ 3.912');
   input('clockRadius',50);assert.equal(el.clockRadiusValue.textContent,'≥ 1.171');
   const col=grid.reduce((v,row)=>v+row[49],0);
   assert.equal(col,mode==='free'?394768299:1000000000);
   assert(el.clockShare.innerHTML.includes((col/1e9).toFixed(3)));
   el.clockMap.onpointerdown({pointerId:3,clientX:W*.01,clientY:H*.01});
   assert.equal(clockProbe.time,0);assert.equal(clockProbe.radius,0);
   el.clockMap.onpointermove({clientX:W+1,clientY:-2});el.clockMap.onpointerup();
   assert.equal(clockProbe.radius,49);assert.equal(clockProbe.time,0);
   assert.equal(el.clockTimeValue.textContent,'0.000 – 0.020');
   if(mode!=='fixed'){
     el.clockPeak.onclick();assert.equal(clockProbe.radius,0);
     assert.equal(el.clockRadiusValue.textContent,'0.000 – 0.277');
   }
 }
 el['clock-free'].onclick();input('clockTime',18);
 console.log('OK two archived 50 × 50 schedules and uniform rates, all time slices, radius tails, peak and pointer');
}
if(process.argv.includes('--clock-only')){click('proof');checkClock();process.exit(0)}
assert.equal(nav.length,5);assert.equal(frame(),8);
el.help.onclick();assert(el.guide.open);el.close.onclick();assert(!el.guide.open);
el.save.onclick();assert.equal(called,1);el.in.onclick();assert(app.cfg.zoom>1);el.out.onclick();
can.onpointerdown({clientX:W/2,clientY:H/2});can.onpointerup({clientX:W/2,clientY:H/2});
assert(app.cfg.selected>=0&&el.readout.innerHTML.includes('Vertices'));el.clear.onclick();
can.onkeydown({key:'ArrowRight',preventDefault(){}});el.reset.onclick();
set('curved',0);assert(el.mValue.textContent.startsWith('5.29695'));set('curved',1);
for(let [s,n] of [['one',1],['long',1],['shell',13],['eight',8]]){set('view',s);assert.equal(frame(),n)}
input('cut',44);assert(app.scene.cut<100);input('spread',40);el.wire.onchange({target:{checked:true}});
click('motion');
for(let i=0;i<9;i++){set('tune',i);assert.equal(frame(),8*(i>5?4:app.payload.S.waves[i].period));assert(app.payload.S.waves[i].value>0)}
input('start',1049);assert.equal(app.cfg.start,1049);assert(el.envelope.innerHTML.includes('2000'));input('amp',16);input('phase',30);el.play.onclick();t0+=25;update(t0);assert(app.cfg.playing&&app.cfg.phase>30/360);
document.hidden=true;listeners.visibilitychange();assert(!app.cfg.playing);
console.log('OK offline script, selection, export, guide, cuts, four geometry views, nine wave lengths and frame advance');
click('stacks');
assert.equal(app.cfg.stack,'crossed');
for(const [k,contacts,bounds] of [['crossed',2,[5294221414427,5294221414596]],['parallel',4,[5295527246241,5295527246427]]]){
  if(k!==app.cfg.stack)set('stack',k);
  const d=app.payload[k],cells=app.scene.a.cells;
  assert.equal(frame(),30);
  assert.equal(new Set(cells.map(c=>[c.i,...c.t].join(','))).size,30);
  assert.equal(d.bounds.join(','),bounds.join(','));
  assert.equal(el.mValue.textContent,String(contacts));
  for(const interval of ['[5.295527246241, 5.295527246427]','[5.294221414427, 5.294221414596]','0.001305831645 to 0.001305832000'])
    assert(el.readout.innerHTML.includes(interval));
  assert.equal([12,14,15].map(n=>cells.filter(c=>c.degree===n).length).join(','),'10,16,4');
  const walls=cells.flatMap(c=>c.polys);
  assert.equal(walls.filter(p=>p.n===5).length,360);
  assert.equal(walls.filter(p=>p.n===6).length,44);
  const blue=cells.filter(c=>c.degree===15);
  for(const c of blue)assert.equal(c.polys.filter(p=>p.n===6&&d.byCell[p.other].length===15).length,contacts/2);
  const seen=cells.filter(c=>c.degree===12).map(c=>c.polys.filter(p=>d.byCell[p.other].length===15).length);
  assert.equal(seen.sort().join(''),k==='crossed'?'2222222244':'0022224444');
}
const blueIds=app.scene.a.cells.filter(c=>c.degree===15).map(c=>c.number).join(',');
el.blueOnly.checked=true;el.blueOnly.onchange();assert.equal(frame(),4);
assert.equal(app.scene.a.cells.map(c=>c.number).join(','),blueIds);
app.cfg.selected=0;app.showData();assert(el.readout.innerHTML.includes('2 blue neighbors'));
can.onkeydown({key:'ArrowRight',preventDefault(){}});const angle=app.cfg.az;
set('stack','crossed');assert.equal(frame(),4);assert.equal(app.cfg.az,angle);assert.equal(app.cfg.selected,-1);
app.cfg.selected=0;app.showData();assert(el.readout.innerHTML.includes('1 blue neighbor,'));
set('stack','wheels');
assert(!el.wheelView.hidden&&el.scene.hidden&&el.view.hidden);
assert.equal(el.name.textContent,'Dodecagon turns');
for(const value of ['[5.295111321693539, 5.295111321693643]','[5.295111322400830, 5.295111322400969]','7.07187 to 7.07430'])
  assert(el.readout.innerHTML.includes(value));
for(const [side,name] of ['align','shift'].entries()){
  // Independently follow the actual archived walls through translated cells.
  const file=require('node:path').join(__dirname,'../investigations/alternates',name+'.json.gz');
  const {sites,faces,periods}=JSON.parse(require('node:zlib').gunzipSync(fs.readFileSync(file)));
  const plan=app.wheelData.plans[side],adj=sites.map(()=>[]);
  assert.equal(sites.length,388);assert.equal(faces.length,2612);
  for(const [i,j,x,y,z] of faces){adj[i].push([j,x,y,z]);adj[j].push([i,-x,-y,-z])}
  const route=[352,234,150,side?29:65];
  let frontier=[[352,0,0,0]];
  const visited=new Set([frontier[0].join()]);
  for(const [step,i] of route.entries()){
    if(step){
      assert(adj[route[step-1]].some(([j,x,y,z])=>j===i&&!x&&!y&&!z));
      const next=[];
      for(const [j,a,b,c] of frontier)for(const [v,x,y,z] of adj[j]){
        const q=[v,a+x,b+y,c+z];
        if(!visited.has(q.join())){visited.add(q.join());next.push(q)}
      }
      frontier=next;
      assert(frontier.some(([j,x,y,z])=>j===i&&!x&&!y&&!z));
      const row=[12,14,15].map(d=>frontier.filter(([j])=>adj[j].length===d).length);
      assert.equal(plan.shells[step-1].join(),row.join());
    }
    const p=plan.path[step];
    for(let j=0;j<3;j++){
      const unit=j===2?1:plan.periods[j][j];
      const position=unit*(sites[i][j]/periods[j][j]-(j===0&&side===0?1:0));
      assert(Math.abs(position-p[j])<1e-7);
    }
    assert.equal(p[3],adj[i].length);
  }
}
for(let depth=1;depth<=3;depth++){
  el['wheel'+depth].onclick();
  const hist=app.wheelData.counts[depth-1];
  const paired=hist.reduce((n,[x,y])=>n+Math.min(x,y),0);
  assert.equal(paired,depth===3?382:388);
  assert.equal(el.mValue.textContent,paired+' / 388');
  for(const i of [0,1]){
    assert.equal(hist.reduce((n,p)=>n+p[i],0),388);
    const types=hist.filter(p=>p[i]>0).length;
    assert.equal(types,depth===1?8:depth===2?16:i?32:30);
    assert(el.wheelMaps.innerHTML.includes(types+' profiles'));
  }
  assert.equal(el['wheel'+depth]['aria-pressed'],'true');
  assert(!/NaN|Infinity|undefined/.test(el.wheelMaps.innerHTML));
}
assert(el.wheelMaps.innerHTML.includes('12, 14, 15, 14')&&el.wheelMaps.innerHTML.includes('12, 14, 15, 15'));
el.save.onclick();assert.equal(download.download,'kelvin-dodecagons-3.svg');
assert(decodeURIComponent(download.href).includes('Shifted walk'));
el.wheel0.onclick();assert.equal(el.mValue.textContent,'388');
console.log('OK wheel tilings, projected path, lifted shells, profile counts, area intervals and SVG export');
for(let k of ['S','bcc','ST','T','Tt']){set('stack',k);assert.equal(frame(),app.payload[k].sites.length)}
assert(el.wheelView.hidden&&!el.scene.hidden&&!el.view.hidden);
console.log('OK two certified 30-cell arrangements, cell identities, periodic contacts and five numerical comparisons');
click('proof');assert(el.proof.innerHTML.includes('5.180253')&&el.proof.innerHTML.includes('assignment/assignment.pdf')&&el.proof.innerHTML.includes('transportclock/radialmap.pdf')&&el.proof.innerHTML.includes('gaussian/outside.pdf')&&el.proof.innerHTML.includes('transportclock/transport.pdf')&&el.proof.innerHTML.includes('gaussian/gaussian.pdf')&&el.proof.innerHTML.includes('stronger/prices.pdf')&&el.proof.innerHTML.includes('5.288332123409')&&el.proof.innerHTML.includes('stronger/tensor.pdf')&&el.proof.innerHTML.includes('19,683')&&el.proof.innerHTML.includes('3,079'));assert(!el.proof.hidden&&el.work.hidden&&el.save.hidden);assert(el.proof.innerHTML.includes('5.288338993087124766'));
for (const item of ['9,936','5.288338993087123494677277','5.288338907786260','2,400','0.00130583','investigations/sampling/sampling.pdf'])
  assert(el.proof.innerHTML.includes(item),item);
el.proof.onclick({target:{dataset:{near:'1'}}});assert(el.proof.innerHTML.includes('5.28833000000'));assert(el.proof.innerHTML.includes('5.28833899309'));
checkClock();
for(let i=0;i<5;i++){
 el['anchor'+i].onclick();assert(el.zoneMap.innerHTML.includes('<svg'));
 assert(el.zoneValue.innerHTML.includes(['Translation','Long waves','Inner rays','Outer boxes','Outer boxes'][i]));
}
input('freq0',650);input('freq1',110);input('freq2',244);assert(el.zoneValue.innerHTML.includes('Inner rays'));
el.zoneMap.onpointerdown({pointerId:3,clientX:W*(34+260*.75)/320,clientY:H*(280-260*.8)/313});
el.zoneMap.onpointerup();assert.equal(app.probe.q.join(','),'750,800,244');
let nOuter=0,minimum=1;
for(let i=0;i<=40;i++)for(let j=0;j<=40;j++)for(let k=0;k<=40;k++){
 const z=app.regionData([i*25,j*25,k*25]);
 assert(Number.isFinite(z.value)&&z.value>=0);
 if(z.kind==='Outer boxes'){assert(z.bound>=.21);nOuter++;minimum=Math.min(minimum,z.bound)}
}
assert(app.regionData([450,0,0]).kind==='Axial waves');
assert(app.regionData([1,0,0]).value>0);
console.log('OK frequency presets, sliders and pointer, outer tests',nOuter,'minimum interpolated',minimum);
click('layers');assert.equal(frame(),31);set('toggle',3);assert.equal(frame(),32);
set('bits','11111111');assert.equal(frame(),24);assert(+el.mValue.textContent>5.29695);
click('geometry');ctx.innerWidth=390;W=350;H=320;canvas.width=W;canvas.height=H;click('layers');assert.equal(app.scene.W,W);
click('stacks');set('stack','crossed');assert.equal(frame(),30);assert.equal(app.scene.W,W);
assert(context2d.getImageData(0,0,W,H).data.some((v,i)=>i%4===3&&v>0));
console.log('OK bound scales, layer toggles, mobile-size redraw');
let volErr=0,areaErr=0,clearance=1;
const sub=(u,v)=>u.map((x,j)=>x-v[j]),dot=(u,v)=>u[0]*v[0]+u[1]*v[1]+u[2]*v[2],cross=([a,b,c],[x,y,z])=>[b*z-c*y,c*x-a*z,a*y-b*x];
for(let i=0;i<256;i++){
 let b=i.toString(2).padStart(8,'0'),m=app.layerModel(b),sum=0,ones=b.replaceAll('0','').length;
 assert.equal(m.sites.length,32-ones);
 for(let j=0;j<m.sites.length;j++){
    let vol=0;
    for(const f of m.byCell[j])for(let p=f.start;p<f.start+f.n;p++){
      const V=[0,1,2].map(l=>sub(m.flat.slice(9*p+3*l,9*p+3*l+3),m.sites[j]));
      const N=cross(sub(V[1],V[0]),sub(V[2],V[0]));
      vol+=dot(N,V[0])/6;sum+=Math.hypot(...N)/2;
    }
    volErr=Math.max(volErr,Math.abs(vol-1));
 }
 areaErr=Math.max(areaErr,Math.abs(sum/m.sites.length-m.top));
 clearance=Math.min(clearance,m.bottom-5.29695057802-.146*ones/m.sites.length);
}
console.log('256 patterns. Max errors after display rounding, volume',volErr,'area',areaErr,'smallest bound clearance',clearance);
assert(volErr<1e-7&&areaErr<1e-7&&clearance>0);

// Integrate the embedded float64 quadratic display nodes, independently of
// the certificate and the tessellator. These checks catch a swapped node,
// missing period translation or incorrect scale. They are numerical only.
for(const key of ['parallel','crossed']){
  const d=app.payload[key],vol=d.sites.map(()=>0);
  const gauss=[[.2386191860831969,.467913934572691],[.6612093864662645,.360761573048139],[.932469514203152,.171324492379170]]
    .flatMap(([a,w])=>[[(1-a)/2,w/2],[(1+a)/2,w/2]]);
  let area=0,start=0;
  for(const [i,j,t,n] of d.faces){
    const right=d.sites[j].map((v,k)=>v+t.reduce((s,x,r)=>s+x*d.L[r][k],0));
    for(let triangle=0;triangle<n;triangle++,start+=18){
      const at=w=>[0,1,2].map(k=>w.reduce((s,x,r)=>s+x*d.mesh[start+3*r+k],0));
      for(const [u,x] of gauss)for(const [b,y] of gauss){
        const v=b*(1-u),c=1-u-v,w=x*y*(1-u);
        const P=at([c*(2*c-1),4*c*v,v*(2*v-1),4*c*u,4*u*v,u*(2*u-1)]);
        const du=at([1-4*c,-4*v,0,4*(c-u),4*v,4*u-1]);
        const dv=at([1-4*c,4*(c-v),4*v-1,-4*u,4*u,0]);
        const J=cross(du,dv);
        vol[i]+=w*dot(sub(P,d.sites[i]),J)/3;vol[j]+=w*dot(sub(right,P),J)/3;
        area+=2*w*Math.hypot(...J);
      }
    }
  }
  assert.equal(start,d.mesh.length);
  const error=Math.max(...vol.map(x=>Math.abs(x-1)));
  const mean=area/vol.length;
  console.log(key,'display model, max volume error',error,'mean area',mean);
  assert(error<1e-12&&mean>=d.bounds[0]/1e12&&mean<=d.bounds[1]/1e12);
}
