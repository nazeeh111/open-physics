'use strict';
/* Exercise the exported data and its actual control functions in isolation.
 * This checks event logic and numeric SVGs, not browser layout.
 */
const fs=require('node:fs'), vm=require('node:vm'), assert=require('node:assert/strict');
const html=fs.readFileSync('instrument.html','utf8');
const scripts=Array.from(html.matchAll(/<script>([\s\S]*?)<\/script>/g),m=>m[1]);
assert.equal(scripts.length,2);
assert.equal(scripts[1].trim(),fs.readFileSync('viewer/app.js','utf8').trim());
assert.equal(/<script[^>]*\bsrc=|<link\b|fetch\(|localStorage|XMLHttpRequest|https?:\/\//.test(html),false);
const map=new Map(), app=fs.readFileSync('viewer/app.js','utf8');
const layoutIds=[...html.slice(0,html.indexOf('<script>')).matchAll(/\bid="(\w+)"/g)].map(m=>m[1]);
let opts=[],slides=[],width=970,redraws=0,hashEvents={};
class Stub {
 constructor(tag='div',id=''){
  this.tag=tag;this.optionList=[];this.children=[];this.textContent='';this._html='';this._id='';
  this.offsetLeft=120;this.offsetWidth=90;this.value='';this.disabled=false;this.max='';this.min='';
  if(id)this.id=id;
 }
 set id(id){this._id=id;map.set(id,this)}
 get id(){return this._id}
 getBoundingClientRect(){return {width}}
 add(option){this.optionList.push(option);if(option.selected||this.optionList.length===1)this.value=String(option.value)}
 append(el){this.children.push(el);if(el.tag==='select')opts.push(el)}
 get innerHTML(){return this._html}
 set innerHTML(h){
  this._html=String(h);
  for(const m of this._html.matchAll(/<(input|output)\b([^>]*)>/g)){
   const a=Object.fromEntries([...m[2].matchAll(/(\w+)="([^"]*)"/g)].map(v=>[v[1],v[2]]));
   if(!a.id)continue;
   const el=new Stub(m[1],a.id);
   if(m[1]==='input'){el.min=a.min;el.max=a.max;el.value=a.value;slides.push(el)}
  }
 }
}
const document={getElementById(id){assert(map.has(id),'Missing element '+id);return map.get(id)},
 createElement:tag=>new Stub(tag),querySelector(q){assert.equal(q,'nav [aria-current]');return new Stub('anchor')}};
const context=vm.createContext({document,location:{hash:''},window:{scrollTo(){},innerWidth:1024,addEventListener(e,f){hashEvents[e]=f}},
 Option:class {constructor(label,value,def,selected){Object.assign(this,{label,value,def,selected})}},console});
function reset(){
 map.clear();for(const id of layoutIds)new Stub('div',id);opts=[];slides=[];
}
reset();
vm.runInContext(scripts[0]+'\n'+scripts[1]+'\nthis.controls={enter,nav,source};',context);
const api=context.controls;
assert.equal(api.nav.length,8);
assert.equal(api.source.pilot.length,15);
for (const c of api.source.pilot) for(const a of c.fields){
 assert(Math.abs(a.actual.reduce((s,p,i)=>s+p*a.size[i],0)/c.n-a.rate)<1e-12);
 assert(Math.abs(a.model.reduce((s,p,i)=>s+p*a.size[i],0)/c.n-a.mean)<1e-12);
}
for(const key of ['reflection','relay','spin']){
  for(const c of api.source[key].cells){
    c.measured.forEach((line,i)=>{
      assert.equal(line.length,c.x.length);
      assert(Math.abs(line.at(-1)-c.first[i]/c.n)<1e-10);
      assert(c.end[i]<=c.first[i]);
    });
  }
}
assert.equal(api.source.spin.cells.at(-1).first[0],83);
assert.equal(api.source.relay.cells.at(-1).first[4],9);
assert.equal(api.source.label.cells.reduce((s,c)=>s+c.count[1],0),58);
assert.deepEqual(Array.from(api.source.response.pairs[1]),['ABBA','BAAB']);
function check(name){
 const out=['figure','legend','stats','explain','details'].map(x=>map.get(x).innerHTML);
 assert(out.every(x=>x.length>5),name+' output missing');
 assert(out[0].startsWith('<svg')&&out[0].endsWith('</svg>'),name+' svg');
 assert(!out.some(x=>/\b(NaN|undefined|Infinity|null)\b/.test(x)),name+' non-finite or unresolved');
 assert((map.get('nav').innerHTML.match(/aria-current="page"/g)||[]).length===1);
 for(const s of slides){
    assert(+s.value>=+s.min&&+s.value<=+s.max,name+' invalid slider');
    assert(map.get(s.id+'value').innerHTML!=='',name+' missing readout');
 }
 redraws++;
}
for(width of [280,955]){
 for(const [id] of api.nav){
    reset();context.location.hash='#'+id;hashEvents.hashchange();hashEvents.resize();check(id);
    if(id==='pilot')assert(!map.get('details').innerHTML.includes('null') && map.get('details').innerHTML.includes('Hidden'));
    if(id==='warning'||id==='filtering')assert(map.get('stats').innerHTML.includes('Hidden'));
    const defaults=opts.map(op=>op.value),minmax=slides.map(s=>s.value);
    // For each selectable value, vary the other menus in pairs, including all pulse and memory combinations.
    const explore=(index)=>{
      if(index===opts.length){
        if(opts.length)opts.at(-1).onchange();
        check(id);
        for(const s of slides){
            for(const x of [s.min,s.max]){
             s.value=x;s.oninput();check(id);
             if((id==='warning'||id==='filtering')&&s.id==='cut'&&x==='0')assert.equal((map.get('details').innerHTML.match(/<tr/g)||[]).length,2);
            }
        }
        slides.forEach((s,j)=>{s.value=String(Math.min(+s.max,+minmax[j]))});
        return;
      }
      const op=opts[index];
      for(const val of op.optionList){
        op.value=String(val.value);
        explore(index+1);
      }
      op.value=defaults[index];
    };
    explore(0);
 }
}
console.log('Verified controls for '+Array.from(api.nav,k=>k[0]).join(', '));
console.log(redraws+' data and SVG checks at two simulated widths. Browser layout was not tested.');
