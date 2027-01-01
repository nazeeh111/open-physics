/* Exercise the shipped script and its real meshes using a small DOM adapter.
   This checks drawing, event handlers and topology. It is not a browser test. */
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const {createCanvas}=require('@napi-rs/canvas');
const html=fs.readFileSync(process.argv[2]||'visual/Kelvin-Atlas.html','utf8');
assert(!html.includes('/*STUDIO*/')&&!html.includes('/*LAYER_DATA*/'));
assert(!/(?:src|action)="https?:/.test(html));
if (!process.argv[2]) assert(!/href="https?:/.test(html));
const js=html.match(/<script>([^]*?)<\/script>/)[1];
const code=new vm.Script(js+'\n;({cfg,scene,payload,layerModel,showData,regionData,probe})');
const el={},listeners={},nav=[],chart=[];
let W=580,H=400,t0=100,called=0,update;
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
 createElement:t=>t==='canvas'?createCanvas(W,H):{click(){called++}}
};
let ctx=vm.createContext({document,console,atob,performance:{now:()=>t0},devicePixelRatio:1,innerWidth:950,
 requestAnimationFrame:f=>{update=f;return 33},scrollTo:()=>{},ResizeObserver:class{constructor(fn){this.f=fn}observe(){this.f()}}});
const app=code.runInContext(ctx);
function click(tab){nav.find(k=>k.dataset.tab===tab).onclick()}
function set(k,v){const e=new Elem('');e.dataset[k]=String(v);el.side.handlers.click({target:e})}
function input(k,v){el[k].oninput({target:{value:v}})}
function frame(){const a=app.scene.a;assert(a.P.every(Number.isFinite)&&a.ix.every(j=>j<a.Y.length));return a.cells.length}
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
for(let k of Object.keys(app.payload)){set('stack',k);assert.equal(frame(),app.payload[k].sites.length)}
click('proof');assert(el.proof.innerHTML.includes('4.8609')&&el.proof.innerHTML.includes('1,402')&&el.proof.innerHTML.includes('3,079'));assert(!el.proof.hidden&&el.work.hidden&&el.save.hidden);assert(el.proof.innerHTML.includes('5.288338993419210015'));
el.proof.onclick({target:{dataset:{near:'1'}}});assert(el.proof.innerHTML.includes('5.28833000000'));assert(el.proof.innerHTML.includes('5.28833899342'));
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
console.log('OK five comparisons, bound scales, layer toggles, mobile-size redraw');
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
