/** Cross-check the actual offline figure calculation against Python's exact counts.
 * Uses built-in Node modules only. No browser or web access is required.
 */
import { readFileSync } from "node:fs";
import { strict as assert } from "node:assert";
import vm from "node:vm";
const read = name => readFileSync(new URL(name, import.meta.url),"utf8");
const html = read("../power.html");
const code = html.match(/<script id="calculation">([\s\S]+?)<\/script>/);
assert.ok(code,"No public calculation script");
const matching = vm.runInNewContext(code[1]+"\nmatching", Object.create(null),{timeout:1000});
const entries = read("examples.csv").trim().split(/\r?\n/).slice(1);
const models = new Map();
let maxError=0;
for(const line of entries) {
  const [count,label,text,ratio,l,h,pure,exact] = line.split(",");
  const m=Number(count);
  if(!models.has(m))models.set(m,matching(m));
  const model=models.get(m);
  const w=label==="benchmark"?Math.sqrt(2/m):label==="product"?model.floor:Number(text);
  assert.ok(Math.abs(w-Number(text))<6e-11);
  assert.ok(Math.abs(w/model.benchmark-Number(ratio))<6e-11);
  const [minimum,achievable]=model.cost(w);
  assert.equal(l,h); assert.equal(exact,"yes");
  const error=Math.max(Math.abs(minimum-Number(l)),Math.abs(achievable-Number(pure)));
  assert.ok(error<1e-7,JSON.stringify({m,label,minimum,achievable,l,pure}));
  maxError=Math.max(maxError,error);
}
const selected=[...html.matchAll(/<option(?: selected)?>(\d+)<\/option>/g)].map(hit=>Number(hit[1]));
assert.ok(selected.length>10 && selected.includes(32));
for(const m of selected){
  const model=matching(m);
  let last=0;
  for(let i=0;i<=200;i++){
    const [a,b]=model.cost(i/200);
    assert.ok(a>=0 && a<=b+1e-10 && b<=model.bits+1e-9 && b>=last-1e-9, JSON.stringify({m,i,a,b,last}));
    last=b;
  }
  assert.equal(model.cost(model.floor)[1],0);
  assert.equal(model.cost(1)[1],Math.floor((m-1)/2));
}
console.log("OK.", entries.length, "CSV rows and", selected.length*201, "figure targets. Maximum CSV error",maxError.toPrecision(3),"bits.");
// Exercise the UI in a small in-memory DOM. This checks events and SVG
// coordinates at two widths, without measuring rendered text.
class Element {
  constructor(tag) {
    this.tag=tag; this.attrs={}; this.events={}; this.children=[];
    this.value=""; this.textContent="";
    this.clientWidth=620; this.clientHeight=360;
  }
  getAttribute(name){ return this.attrs[name]; }
  setAttribute(name,value){ this.attrs[name]=String(value); }
  addEventListener(name,func){ this.events[name]=func; }
  append(item){ this.children.push(item); }
  replaceChildren(){ this.children=[]; }
  getBoundingClientRect(){ return {left:12}; }
  setPointerCapture(id){ this.pointer=id; }
  hasPointerCapture(id){ return this.pointer===id; }
}
const ids=new Map([...html.matchAll(/\bid="([^"]+)"/g)].map(m=>[m[1],new Element(m[1])]));
const el=id=>{assert.ok(ids.has(id), "Missing "+id); return ids.get(id);};
for(const [,id,label] of html.matchAll(/<[^>]+?\bid="([^"]+)"[^>]*>([^<]+)<\//g)){
  if(ids.has(id)) el(id).textContent=label;
}
el("m").value="32";
const script=html.match(/<script>([\s\S]+?)<\/script>/)[1];
let resize;
const mock={
  document:{getElementById:el,createElementNS:(_ns,name)=>new Element(name)},
  ResizeObserver:class {
    constructor(onresize){ resize=onresize; }
    observe(node){ assert.equal(node,el("plot")); }
  },
};
vm.runInNewContext(code[1]+"\n"+script,mock,{timeout:30000});
assert.equal(el("answer").textContent,"4.681 bits");
for(const width of [286,620]) {
  const chart=el("plot");
  chart.clientWidth=width;
  resize();
  for(const m of [2,3,32,95,1024]){
    el("m").value=String(m);
    el("m").events.change();
    for(const id of ["prod","bench","full"]){
      el(id).events.click();
      assert.equal(el("costtitle").textContent,"Minimum relative entropy");
      assert.equal(el(id).attrs["aria-pressed"],"true");
      if(id==="prod") assert.equal(el("answer").textContent,"0 bits");
      if(id==="bench") assert.ok(el("compare").textContent.startsWith("Matches"));
      if(id==="full") assert.equal(parseInt(el("answer").textContent,10), Math.floor((m-1)/2));
    }
    el("w").value="500";
    el("w").events.input();
    assert.equal(el("labelw").textContent,"50%");
    assert.ok(el("purereading").textContent.includes("pure construction"));
    if(m===95) assert.equal(el("answer").textContent,"17.287 bits");
    for(const node of chart.children){
      assert.doesNotMatch(JSON.stringify(node.attrs), /NaN|undefined|Infinity/);
      if(node.tag==="circle") assert.ok(Number(node.attrs.cx)>=0 && Number(node.attrs.cx)<=width);
    }
    chart.events.pointerdown({pointerId:3,clientX:9});
    assert.equal(el("labelw").textContent,"0%");
    chart.events.pointermove({pointerId:3,clientX:width+30});
    assert.equal(el("labelw").textContent,"100%");
  }
}
console.log("OK. Presets, slider, pointer clamping and finite chart coordinates at two widths.");
