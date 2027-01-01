/* Local fan evaluator and orthographic renderer. Models contain no pre-rendered geometry images. */
const V3={
  plus:(a,b)=>a.map((x,j)=>x+b[j]), sub:(a,b)=>a.map((x,j)=>x-b[j]),
  scale:(a,s)=>a.map(x=>x*s), dot:(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2],
  unit:p=>{let d=Math.hypot(...p)||1;return p.map(x=>x/d)},
  cross:([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a],
  sum:(a,b,t=1)=>a.map((x,j)=>x+t*b[j]),
  map:(x,R)=>R.map(row=>V3.dot(row,x)),
  shift:(t,P)=>[0,1,2].map(i=>t[0]*P[0][i]+t[1]*P[1][i]+t[2]*P[2][i])
};
const {plus,sub,scale,dot,unit,cross,sum}=V3;
const zero=[0,0,0],tau=2*Math.PI;
function decode(b,Type=Float32Array){let s=atob(b);return new Type(Uint8Array.from(s,c=>c.charCodeAt(0)).buffer)}
function dataInit(D){
  for(let d of Object.values(D)){
    for(let k of ['flat','patch','mesh']) if(d[k]) d[k]=decode(d[k]);
    if(d.mesh64){d.mesh=decode(d.mesh64,Float64Array);delete d.mesh64}
    for(let w of (d.waves||[])) {w.re=decode(w.re);w.im=decode(w.im)}
    d.byCell=d.sites.map(()=>[]);
    let start=0;
    d.faces.forEach(([i,j,t,n],f)=>{
      d.byCell[i].push({f,start,t:zero,side:1,other:j,n});
      d.byCell[j].push({f,start,t:scale(t,-1),side:-1,other:i,n});
      start+=n;
    })
  }
}
function lattice(n){
  const q=[],ind=[],edge=[],map=[];
  for(let a=0;a<=n;a++){map[a]=[];for(let b=0;b<=n-a;b++){
    let k=q.length; map[a][b]=k;
    const c=(n-a-b)/n,x=a/n,y=b/n;
    q.push({u:c,a:x,b:y,w:[c*(2*c-1),4*c*y,y*(2*y-1),4*c*x,4*x*y,x*(2*x-1)]});
    if(a+b==n)edge.push(k);
  }}
  for(let i=0;i<n;i++)for(let j=0;j<n-i;j++){
    ind.push(map[i][j],map[i+1][j],map[i][j+1]);
    if(i+j+1<n)ind.push(map[i+1][j+1],map[i][j+1],map[i+1][j]);
  }
  return {q,ind,edge}
}
const grid8=lattice(8),grid4=lattice(4),grid2=lattice(2);
function control(a,t,i,k=6){const q=3*(t*k+i);return [a[q],a[q+1],a[q+2]]}
function point(a,t,w){const p=[0,0,0];let id=3*t*w.length;
  for(let k=0;k<w.length;k++){const s=w[k];for(let j=0;j<3;j++)p[j]+=s*a[id++]}
  return p;
}
const cellRGB={12:[0.98,0.657,0.236],14:[.17,.67,.697],15:[.41,.60,.83],16:[.87,.40,.35]};
function piecesFor(d,s){
  if(d.lifts)return d.lifts.map(([i,t],j)=>[i,t,j+1]).filter(([i])=>!s.blueOnly||d.byCell[i].length===15);
  if(s.tab==='motion'){
    const m=blocksOnScreen(d.waves[s.w].period);
    return Array.from({length:8*m},(_,j)=>[j%8,[Math.floor(j/8),0,0]]);
  }
  if(s.tab==='geometry'){
    if(s.view==='one')return [[0,zero]];
    if(s.view==='long')return [[2,zero]];
    if(s.view==='shell')return [[0,zero],...d.byCell[0].map(({f})=>[d.faces[f][1],d.faces[f][2]])];
  }
  return d.sites.map((_,i)=>[i,zero])
}
function geometry(d,s) {
  const spec=piecesFor(d,s), wave=s.tab==='motion'?d.waves[s.w]:null;
  const grid=s.tab==='layers'?grid2:wave?grid2:s.tab==='geometry'&&s.curved?grid8:grid4;
  let raw=[],ix=[],cells=[],pcount=0;
  const centers=spec.map(([i,t])=>plus(d.sites[i],V3.shift(t,d.L)));
  const mean=scale(centers.reduce(plus),1/centers.length);
  let Y=[],R=[],I=[],B=[],W=[],V=[],groups=[];
  for(let index=0;index<spec.length;index++){
    const [i,t,number=index+1]=spec[index], cent=sub(centers[index],mean);
    const degree=d.byCell[i].length;
    let item={index,i,t,number,layer:d.tags?.[i],center:cent,degree,polys:[],color:cellRGB[degree]||[.45,.64,.71],first:ix.length};
    cells.push(item);
    for (const face of d.byCell[i]){
      const key=plus(t,face.t),offset=sub(V3.shift(key,d.L),mean);
      const phase=wave?tau*key[0]/wave.period:0;
      const co=Math.cos(phase),si=Math.sin(phase);
      const poly={f:face.f,n:face.n,points:[],other:face.other,ind:[],center:null};
      item.polys.push(poly);
      let nbase=Y.length;
      for(let k=face.start;k<face.start+face.n;k++){
        const base=Y.length;
        for(let j=0;j<grid.q.length;j++){
          let {u,a,b,w}=grid.q[j],v,r=zero,l=zero;
          if(s.tab==='geometry'||s.tab==='layers')v=s.tab==='geometry'&&s.curved?control(d.patch,k,j,grid.q.length):point(d.flat,k,[u,a,b]);
          else v=point(d.mesh,k,w);
          if(wave){
            const rr=point(wave.re,k,w),ii=point(wave.im,k,w);
            r=sum(scale(rr,co),ii,-si);l=sum(scale(rr,si),ii,co)
          }
          Y.push(plus(v,offset));R.push(r);I.push(l);B.push(u);W.push(index);
        }
        const f=grid.ind;
        for(let a=0;a<f.length;a+=3){
          let l=base+f[a],m=base+f[a+1],n=base+f[a+2];
          if(face.side<0)[m,n]=[n,m];
          ix.push(l,m,n);poly.ind.push(l,m,n)
        }
        for(let j=grid.edge.length-1;j>0;j--)poly.points.push(base+grid.edge[j]);
      }
      poly.center=nbase;
    }
    item.last=ix.length;
  }
  // Average triangle normals on each fan sample, retaining the dihedral angle at a junction.
  function normals(z){
    const v=z.map(()=>[0,0,0]);
    for(let i=0;i<ix.length;i+=3){
      const a=ix[i],b=ix[i+1],c=ix[i+2],p=cross(sub(z[b],z[a]),sub(z[c],z[a]));
      for(let j of [a,b,c])for(let d=0;d<3;d++)v[j][d]+=p[d]
    }
    if(s.tab!=='layers')for(let c of cells)for(let f of c.polys){
      const uniq=new Map();
      const start=f.center,n=grid.q.length;
      for(let k=0;k<f.n;k++)for(let j=0;j<n;j++)if(!grid.q[j].a||!grid.q[j].b){
        let i=start+k*n+j;const u=z[i].map(x=>Math.round(x*1e5)).join(',');
        if(uniq.has(u)){const p=uniq.get(u);for(let a=0;a<3;a++)p[a]+=v[i][a];v[i]=p}
        else uniq.set(u,v[i])
      }
    }
    return v.map(unit)
  }
  const N=normals(Y), nr=wave?normals(Y.map((p,k)=>sum(p,R[k],.001))):null, ni=wave?normals(Y.map((p,k)=>sum(p,I[k],.001))):null;
  const P=new Float32Array(Y.length*22);
  for(let i=0;i<Y.length;i++){
    P.set([...Y[i],...N[i],...R[i],...I[i],...wave?scale(sub(nr[i],N[i]),1e3):zero,...wave?scale(sub(ni[i],N[i]),1e3):zero,B[i],...cells[W[i]].center],i*22)
  }
  return {Y,N,R,I,W,cells,P,ix:new Uint16Array(ix),wave}
}
const vshader=`
precision highp float;
attribute vec3 pos, normal, re, im, dre, dim, ctr;
attribute float edge;
uniform mat3 rot;
uniform vec2 scalePos, centerPos, phase;
uniform float spread, depthScale;
varying vec3 vN,vY,vR;
varying float d;
void main() {
   vec3 v=pos+phase.x*re+phase.y*im+ctr*spread;
   vY=rot*v; vR=rot*(v-ctr*(1.+spread));
   vN=rot*normalize(normal+dre*phase.x+dim*phase.y);
   d=edge;
   gl_Position=vec4((vY.xy-centerPos)*scalePos,-vY.z*depthScale,1.);
}`;
const fshader=`
#extension GL_OES_standard_derivatives : enable
precision highp float;
uniform vec3 paint;
uniform float cut,wire,detail,focus,ratio,shade;
uniform vec3 peers[14];
varying vec3 vN,vY,vR;
varying float d;
float sat(float a){return clamp(a,0.,1.);}
float rect(vec3 r,vec3 c, vec3 axis,float a, float b,float softness){
 vec3 X=normalize(cross(axis,c)),Y=normalize(cross(c,X));
 float q=dot(r,c);
 vec2 uv=abs(vec2(dot(r,X),dot(r,Y))/max(.03,q));
 return smoothstep(0.,.4,q)*(1.-smoothstep(a,a+softness,uv.x))*(1.-smoothstep(b,b+softness,uv.y));
}
void main() {
 if(vY.z>cut)discard;
 vec3 N=normalize(vN), V=vec3(0.,0.,1.);
 float front=sign(N.z);
 if(front<0.)N=-N;
 vec3 L=normalize(vec3(-.65,.95,.6)), L2=normalize(vec3(1.,.45,.35));
 float rim=pow(1.-abs(N.z),2.3);
 vec3 R=reflect(-V,N);
 float ao=0.;
 for(int i=0;i<14;i++){
    vec3 D=peers[i]-vY;
    float rr=max(.22,dot(D,D));
    ao+=max(0.,dot(N,D)*inversesqrt(rr)+.28)*(.20/rr)*(1.-smoothstep(.55,2.4,sqrt(rr)));
 }
 ao=exp(-.91*min(ao,2.6));
 float nd=dot(N,L);
 float soft=mix(.43,1.,sat(.52+.61*nd))+.14*sat(dot(N,L2));
 vec3 col=paint;
 vec3 cold=mix(vec3(.025,.083,.125),paint*.50,sat(.4+N.y*.5));
 col=mix(cold,paint,sat(.52+.6*nd+.15*N.y));
 col+=vec3(.082,.10,.12)*sat(.38+N.z*.6+.28*N.y);
 float glint=rect(R,normalize(vec3(-.72,.98,.1)),vec3(.1,1.,0.),.34,1.08,.36);
 float box=rect(R,normalize(vec3(.82,.36,-.7)),vec3(.1,1.,-.2),.15,1.25,.27);
 float sky=smoothstep(-.28,.92,R.y);
 col+=vec3(.33,.36,.37)*sky*.68+vec3(.24,.24,.23)*glint+vec3(.15,.20,.23)*box;
 col=mix(col,vec3(.92,.99,.98),rim*.34);
 col+=vec3(.10,.075,.04)*smoothstep(.54,1.,-N.y);
 col*=mix(.23,1.,ao);
 col+=vec3(.04,.065,.09)*(1.-ao);
 col*=mix(.88,1.,sat(.45+vY.z*.28));
 if(front<0.)col=mix(col*.69,paint*.5,.25);
 float fw=max(.0001,length(vec2(dFdx(d),dFdy(d))));
 float distance=d/fw/ratio;
 float outline=1.-smoothstep(.18*detail,.90*detail,distance);
 float spec=(1.-smoothstep(.1,.83,abs(distance-1.16)))*detail;
 float clipped=1.-smoothstep(.25,1.5,(cut-vY.z)/max(.00001,fwidth(vY.z))/ratio);
 vec3 ink=mix(vec3(.035,.11,.15),paint*.45,.28);
 col=mix(col,vec3(1.,.995,.93),spec*(.23+.25*sky));
 col=mix(col,ink,outline*.87);
 if(wire>.5) {if(distance>1.12 && clipped<.01)discard;col=paint*.55+vec3(.05,.07,.08);}
 col=mix(col,vec3(.055,.17,.19),clipped);
 col=mix(col,vec3(.86,.91,.92),shade*.68);
 col=mix(col,vec3(.99,.853,.52),focus*.19);
 gl_FragColor=vec4(col,1.);
}`;
class Studio {
  constructor(canvas){
    this.canvas=canvas;this.bounds=null;this.pickIndex=-1;
    let g=canvas.getContext('webgl',{antialias:true,preserveDrawingBuffer:true,alpha:true,premultipliedAlpha:true});
    if(g&&g.getExtension('OES_standard_derivatives')){
      try{
        this.g=g;
        let pg=g.createProgram();
        for(let [kind,source] of [[g.VERTEX_SHADER,vshader],[g.FRAGMENT_SHADER,fshader]]){
          let sh=g.createShader(kind);g.shaderSource(sh,source);g.compileShader(sh);
          if(!g.getShaderParameter(sh,g.COMPILE_STATUS))throw Error(g.getShaderInfoLog(sh));
          g.attachShader(pg,sh);
        }
        g.linkProgram(pg);if(!g.getProgramParameter(pg,g.LINK_STATUS))throw Error(g.getProgramInfoLog(pg));
        g.useProgram(pg);this.pg=pg;this.pv=g.createBuffer();this.pi=g.createBuffer();
        this.loc={};for(let k of ['paint','rot','phase','cut','spread','scalePos','centerPos','depthScale','wire','detail','ratio','peers[0]','focus','shade'])this.loc[k]=g.getUniformLocation(pg,k);
        g.enable(g.DEPTH_TEST);g.depthFunc(g.LEQUAL);g.clearColor(0,0,0,0);g.disable(g.CULL_FACE)
      }catch(e){console.warn('Software renderer requested',e.message);this.g=null}
    }
    if(!this.g){
      if(g){this.canvas=canvas.cloneNode();canvas.replaceWith(this.canvas)}
      this.ctx=this.canvas.getContext('2d');
    }
    this.resize();
  }
  resize(){
    const can=this.canvas,box=can.getBoundingClientRect();
    this.ratio=Math.min(2.25,devicePixelRatio||1);
    const w=Math.max(1,Math.round(box.width*this.ratio)),h=Math.max(1,Math.round(box.height*this.ratio));
    if(can.width!=w||can.height!=h){can.width=w;can.height=h}
    this.W=w;this.H=h;
  }
  build(model,s){
    const a=this.a=geometry(model,s);
    if(a.Y.length>65535)throw Error('Indexed mesh limit exceeded');
    const g=this.g;
    if(g){
      g.bindBuffer(g.ARRAY_BUFFER,this.pv);g.bufferData(g.ARRAY_BUFFER,a.P,g.STATIC_DRAW);
      g.bindBuffer(g.ELEMENT_ARRAY_BUFFER,this.pi);g.bufferData(g.ELEMENT_ARRAY_BUFFER,a.ix,g.STATIC_DRAW);
      for(let [k,i,v] of [['pos',0,3],['normal',3,3],['re',6,3],['im',9,3],['dre',12,3],['dim',15,3],['edge',18,1],['ctr',19,3]]){
        let j=g.getAttribLocation(this.pg,k);
        if(j>=0){g.enableVertexAttribArray(j);g.vertexAttribPointer(j,v,g.FLOAT,false,88,i*4)}
      }
    }
    this.setup(s)
  }
  setup(s){
    let u=Math.cos(s.az),v=Math.sin(s.az),a=Math.cos(s.el),b=Math.sin(s.el);
    this.R=[[u,0,-v],[-b*v,a,-b*u],[a*v,b,a*u]];
    const c=this.a.cells;
    const pe=c.map(o=>V3.map(scale(o.center,1+s.spread),this.R));
    this.pe=pe;
    let lower=[1e4,1e4,1e4],upper=[-1e4,-1e4,-1e4];
    for(let i=0;i<c.length;i++)for(let k=0;k<3;k++){
      const h=this.a.wave?.96:.735;
      lower[k]=Math.min(lower[k],pe[i][k]-h);upper[k]=Math.max(upper[k],pe[i][k]+h)
    }
    const px=Math.min(this.W/(upper[0]-lower[0]),this.H/(upper[1]-lower[1]))*s.zoom*(this.a.wave?.91:.955);
    this.scale=px;
    this.x0=(upper[0]+lower[0])*.5;this.y0=(upper[1]+lower[1])*.5;
    this.cut=s.cut===0?1e3:upper[2]-(upper[2]-lower[2])*s.cut;
    this.depth=1/(Math.max(upper[2],-lower[2])+2)
  }
  draw(s){
    const a=this.a,gl=this.g;
    const t=(+s.phase+(a.wave?(s.start||0)/a.wave.period:0))*tau;
    this.phase=a.wave?[s.amplitude*Math.cos(t),-s.amplitude*Math.sin(t)]:[0,0];
    if(!gl){this.software(s);return}
    const g=gl,L=this.loc;
    g.viewport(0,0,this.W,this.H);g.clear(g.COLOR_BUFFER_BIT|g.DEPTH_BUFFER_BIT);
    g.uniformMatrix3fv(L.rot,false,new Float32Array([0,1,2].flatMap(k=>this.R.map(u=>u[k]))));
    g.uniform2f(L.scalePos,this.scale*2/this.W,this.scale*2/this.H);g.uniform2f(L.centerPos,this.x0,this.y0);
    g.uniform2fv(L.phase,this.phase);
    for(let [k,v] of Object.entries({cut:this.cut,spread:s.spread,depthScale:this.depth,wire:+s.wire,detail:s.tab==='motion'?.75:1,ratio:this.ratio}))g.uniform1f(L[k],v);
    for(let c of a.cells){
      let list=this.pe.map((x,j)=>[Math.hypot(...sub(x,this.pe[c.index])),j,x]).filter(x=>x[1]!==c.index&&x[0]<2.75).sort((a,b)=>a[0]-b[0]).slice(0,14);
      let pp=Array.from({length:14},(_,j)=>list[j]?list[j][2]:[120,120,120]).flat();
      g.uniform3fv(L['peers[0]'],pp);g.uniform3fv(L.paint,c.color);
      g.uniform1f(L.focus,s.selected===c.index?1:0);g.uniform1f(L.shade,s.selected>=0&&s.selected!==c.index?1:0);
      g.drawElements(g.TRIANGLES,c.last-c.first,g.UNSIGNED_SHORT,c.first*2);
    }
  }
  screen(s){
    let a=this.a, [r,i]=this.phase;
    return a.Y.map((y,j)=>{
      let p=sum(y,a.cells[a.W[j]].center,s.spread);
      if(a.wave)p=sum(sum(p,a.R[j],r),a.I[j],i);
      let [x,b,z]=V3.map(p,this.R);
      return [this.W/2+this.scale*(x-this.x0),this.H/2-this.scale*(b-this.y0),z]
    })
  }
  pick(s,x,y){
    let p=this.screen(s),best=-1,d=-1e6,q=this.a.ix;
    x*=this.ratio;y*=this.ratio;
    for(let j=0;j<q.length;j+=3){
      let a=p[q[j]],b=p[q[j+1]],c=p[q[j+2]];
      let dx=x-a[0],dy=y-a[1],rx=b[0]-a[0],ry=b[1]-a[1],sx=c[0]-a[0],sy=c[1]-a[1];
      let det=rx*sy-ry*sx;
      if(Math.abs(det)<1e-8)continue;
      let u=(dx*sy-dy*sx)/det,v=(rx*dy-ry*dx)/det;
      if(u>=0&&v>=0&&u+v<=1){
        let z=a[2]+u*(b[2]-a[2])+v*(c[2]-a[2]);
        if(z>d&&z<=this.cut){d=z;best=this.a.W[q[j]]}
      }
    }
    return best
  }
  software(s){raster(this,s)}
}
