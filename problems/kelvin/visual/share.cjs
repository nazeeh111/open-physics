// Generate a wide scientific cover without any external images.
// Requires Node, @napi-rs/canvas, sharp and a C++17 compiler.
const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const cp=require('node:child_process'),sharp=require('sharp');
const {createCanvas,loadImage}=require('@napi-rs/canvas');
const root='visual/',tmp='.scratch/';
fs.mkdirSync(tmp,{recursive:true});
const data=JSON.parse(fs.readFileSync(root+'models.json','utf8'));
function writeModel(){
  const ctx=vm.createContext({payload:data,atob,console,Math,Float32Array,Uint8Array});
  const js=['raster','studio'].map(f=>fs.readFileSync(root+f+'.js','utf8')).join('\n');
  const a=vm.runInContext(js+'\ndataInit(payload);geometry(payload.S,{tab:"geometry",view:"eight",curved:true})',ctx);
  assert.equal(a.cells.length,8);assert.equal(a.ix.length,3*35328);
  const size=a.Y.length, pts=new Float32Array(size*9);
  for(let i=0;i<size;i++){
    const c=a.cells[a.W[i]];
    pts.set([...a.Y[i].map((v,j)=>v+c.center[j]*.166),...a.N[i],a.P[i*22+18],a.W[i],c.degree],9*i);
  }
  assert(pts.every(Number.isFinite));
  fs.writeFileSync(tmp+'foam-view.bin',Buffer.concat([
      Buffer.from(new Uint32Array([size,a.ix.length/3]).buffer),
      Buffer.from(pts.buffer),Buffer.from(new Uint32Array(a.ix).buffer)]));
}
function render(size,count,frames,prefix){
  const bin=tmp+'render-native';
  cp.execFileSync(process.env.CXX||'c++',['-O3','-std=c++17',root+'render.cpp','-o',bin]);
  cp.execFileSync(bin,[tmp+'foam-view.bin',size,count,frames,tmp+prefix]);
}
async function rawImage(name,size){
  const file=tmp+name+'.rgba';
  const bytes=fs.readFileSync(file);
  assert.equal(bytes.length,4*size*size);
  return sharp(bytes,{raw:{width:size,height:size,channels:4}}).png().toBuffer()
}
async function cover(){
  let size=1760;
  if(!process.argv.includes('--compose')){
    writeModel();render(size,192,1,'foam-');
  }
  const model=await loadImage(await rawImage('foam-0',size));
  const W=2400,H=1260,canvas=createCanvas(W,H),g=canvas.getContext('2d');
  const ink='#102e32',teal='#006c71',gold='#985113',lt='#f2f6f2';
  const fill=(s,x,y,font,t=ink)=>{g.font=font;g.fillStyle=t;g.fillText(s,x,y)};
  const line=(x,y,a,b,color,width)=>{g.beginPath();g.strokeStyle=color;g.lineWidth=width;g.moveTo(x,y);g.lineTo(a,b);g.stroke()};
  const bg=g.createLinearGradient(0,0,W,H*.5);
  bg.addColorStop(0,'#f5f7f1');bg.addColorStop(1,'#e2eee9');
  g.fillStyle=bg;g.fillRect(0,0,W,H);
  for(let i=0;i<21;i++)for(let j=0;j<23;j++){
    let x=1200+i*58,y=j*58+15;
    g.beginPath();g.arc(x,y,2.2,0,2*Math.PI);g.fillStyle='#b4cfca';g.fill()
  }
  g.save();g.translate(1760,642);g.strokeStyle='#b0cdca';g.lineWidth=1.6;
  for(let n of [499,553]){
    g.beginPath();g.arc(0,0,n,0,2*Math.PI);g.stroke();
  }
  for(let i=0;i<104;i++){
    const a=i*Math.PI/52,b=i%13?560:583;
    line(548*Math.cos(a),548*Math.sin(a),b*Math.cos(a),b*Math.sin(a),'#83aaa9',i%13?1.7:3.2)
  }
  g.restore();
  // Narrow ellipse under the assembly, kept separate from the outside contour.
  g.save();g.translate(1758,1204);g.scale(1,.115);
  const shadow=g.createRadialGradient(0,0,0,0,0,420);
  shadow.addColorStop(0,'rgba(7,43,53,.23)');shadow.addColorStop(1,'rgba(7,43,53,0)');
  g.fillStyle=shadow;g.fillRect(-420,-420,840,840);g.restore();
  g.drawImage(model,1171,30,1184,1184);
  const mono='Menlo, "DejaVu Sans Mono", monospace',sans='"Helvetica Neue", Arial, sans-serif';
  line(112,152,186,152,teal,6);
  fill('OPEN PHYSICS',215,164,'bold 35px '+sans,teal);
  fill(' /  GEOMETRY',504,164,'35px '+mono,teal);
  fill('Kelvin Atlas',101,464,'bold 164px Georgia, "Times New Roman", serif',ink);
  fill('Can a wave through thousands',113,621,'54px '+sans,ink);
  fill('of cells reduce the area of',113,700,'54px '+sans,ink);
  fill('the Weaire–Phelan foam?',113,779,'54px '+sans,ink);
  line(113,924,1022,924,'#a8bfbb',2);
  const counts=[['08','cells'],['54','walls'],['46','junctions']];
  for(let i=0;i<3;i++){
    let x=113+314*i;
    fill(counts[i][0],x,1046,'bold 69px '+mono,i===0?gold:teal);
    fill(counts[i][1],x,1110,'38px '+sans,'#486365')
  }
  const img=canvas.toBuffer('image/png');
  await sharp(img).resize(1600,840).png().toFile(root+'kelvin-atlas.png');
  await sharp(img).resize(1200,630).png().toFile(tmp+'share-view.png');
  console.log('Cover 1600 by 840, eight corrected cells, 35,328 triangles.')
}
cover().catch(e=>{console.error(e);process.exitCode=1});

