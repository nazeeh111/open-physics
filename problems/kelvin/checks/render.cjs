const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const {createCanvas}=require('@napi-rs/canvas');
const payload=JSON.parse(fs.readFileSync('visual/models.json','utf8'));
let ctx=vm.createContext({document:{querySelector:()=>({textContent:fs.readFileSync('visual/layers.json','utf8')})},console,payload,atob,Float32Array,Uint8Array,Math,devicePixelRatio:2});
let code=['visual/raster.js','visual/studio.js','visual/sequence.js','visual/travelling.js'].map(f=>fs.readFileSync(f,'utf8')).join('\n');
const API=vm.runInContext(code+'\ndataInit(payload);({Studio,layerModel})',ctx);
let W=990,H=610;
const canvas=createCanvas(W*2,H*2);
let adapter={getContext(kind){return kind==='2d'?canvas.getContext('2d'):null},getBoundingClientRect(){return {width:W,height:H}}};
const scene=new API.Studio(adapter);
const cases=[['repeat','S','geometry','eight',-.63,.42,.16,0],['shell','S','geometry','shell',-.63,.42,.20,.42],['twelve','S','geometry','one',-.63,.42,0,0],['fourteen','S','geometry','long',-.63,.42,0,0],['wave','S','motion','eight',-.1,1.05,.015,0],['layers','S','layers','eight',-.19,.58,.095,0],['compare','ST','stacks','eight',-.55,.46,.1,0]];
for(let [name,k,tab,view,az,el,spread,cut] of cases){
 const s={tab,view,az,el,spread,cut,curved:true,wire:false,selected:-1,phase:.16,w:2,amplitude:.14,zoom:1};
 scene.build(tab==="layers"?API.layerModel("00110000"):payload[k],s);scene.draw(s);
 let j=scene.pick(s,W/2,H/2);
 let r=createCanvas(W,H),g=r.getContext('2d');
 g.fillStyle='#ffffff';g.fillRect(0,0,W,H);g.drawImage(canvas,0,0,W,H);
 fs.writeFileSync('.scratch/'+name+'.png',r.toBuffer('image/png'));
 fs.writeFileSync('.scratch/'+name+'2x.png',canvas.toBuffer('image/png'));
 let A=scene.a;
 assert(A.P.every(Number.isFinite));assert(A.ix.every(i=>i<A.Y.length));
 console.log(name,A.cells.length,A.Y.length,A.ix.length/3,j);
 if(tab==='motion')for(let w=0;w<6;w++){s.w=w;scene.build(payload[k],s);assert.equal(scene.a.cells.length,8*payload.S.waves[w].period)}
}
