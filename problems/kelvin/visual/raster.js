/* Depth-buffer renderer for devices with WebGL disabled, also used for figures.
   Same tessellation and orthographic camera as the GPU path. */
function raster(scene,s){
  const {W,H,a}=scene,ctx=scene.ctx,P=scene.screen(s),ratio=scene.ratio;
  const img=ctx.createImageData(W,H),rgba=img.data,size=W*H;
  const Z=new Float32Array(size);Z.fill(-1e6);
  const view=scene.R,[ar,ai]=scene.phase;
  const L=unit([-.65,.95,.6]),fill=unit([1,.45,.35]),box1=unit([-.72,.98,.10]),box2=unit([.82,.36,-.7]);
  const sat=x=>Math.min(1,Math.max(0,x)),smooth=x=>{x=sat(x);return x*x*(3-2*x)};
  const mix=(x,y,t)=>x*(1-t)+y*t;
  function panel(ctr,axis,width,height,r){
    let u=unit(cross(axis,ctr)),v=unit(cross(ctr,u));
    return ray=>{
      let d=dot(ray,ctr);if(d<=.02)return 0;
      return smooth(d/.4)*(1-smooth((Math.abs(dot(u,ray))/d-width)/r))*(1-smooth((Math.abs(dot(v,ray))/d-height)/r))
    }
  }
  const A=panel(box1,[.1,1,0],.34,1.08,.36),B=panel(box2,[.1,1,-.2],.15,1.25,.27);
  const nearby=scene.pe.map((p,i)=>scene.pe.filter((q,j)=>i!==j&&Math.hypot(p[0]-q[0],p[1]-q[1],p[2]-q[2])<2.75));
  const base=[.025,.083,.125],bright=[.082,.1,.12],shine=[.33,.36,.37],cool=[.15,.20,.23],warm=[.10,.075,.04];
  const values=new Float32Array(P.length*5);
  for(let i=0;i<P.length;i++){
    const xyz=P[i],c=a.W[i],col=a.cells[c].color,w=a.P,j=i*22;
    let nx=w[j+3]+ar*w[j+12]+ai*w[j+15],ny=w[j+4]+ar*w[j+13]+ai*w[j+16],nz=w[j+5]+ar*w[j+14]+ai*w[j+17];
    let n=V3.map(unit([nx,ny,nz]),view),front=n[2]>=0;
    if(!front)n=scale(n,-1);
    let x=(xyz[0]-W*.5)/scene.scale+scene.x0,y=(H*.5-xyz[1])/scene.scale+scene.y0,z=xyz[2],occ=0;
    for(let l of nearby[c]){
      let f=l[0]-x,g=l[1]-y,k=l[2]-z,r2=Math.max(.22,f*f+g*g+k*k),d=Math.sqrt(r2);
      occ+=Math.max(0,(n[0]*f+n[1]*g+n[2]*k)/d+.28)*(.20/r2)*(1-smooth((d-.55)/1.85));
    }
    let ao=Math.exp(-.91*Math.min(2.6,occ)), nd=dot(n,L), R=[2*n[2]*n[0],2*n[2]*n[1],2*n[2]**2-1];
    const rim=.34*(1-n[2])**2.3,sky=smooth((R[1]+.28)/1.20),g=A(R),b=B(R),v=smooth((-n[1]-.54)/.46);
    for(let q=0;q<3;q++){
      let p=col[q];
      let V=mix(mix(base[q],p*.5,sat(.4+n[1]*.5)),p,sat(.52+.6*nd+.15*n[1]));
      V+=bright[q]*sat(.38+n[2]*.6+.28*n[1])+shine[q]*sky*.68+.24*g+cool[q]*b;
      V=mix(V,[.92,.99,.98][q],rim)+warm[q]*v;
      V*=.23+.77*ao;V+=[.04,.065,.09][q]*(1-ao);
      V*=.88+.12*sat(.45+z*.28);
      if(!front)V=.75*.69*V+.125*p;
      if(s.selected>=0&&s.selected!=c)V=mix(V,[.86,.91,.92][q],.68);
      if(s.selected===c)V=mix(V,[.99,.853,.52][q],.19);
      values[i*5+q]=V*255;
    }
    values[i*5+3]=.23+.25*sky;values[i*5+4]=w[j+18];
  }
  const color=a.cells.map(c=>c.color.map((x,q)=>mix([.035,.11,.15][q],.45*x,.28)*255));
  const ix=a.ix,det=scene.cut,width=s.tab==='motion'?.75:1;
  for(let j=0;j<ix.length;j+=3){
    const i0=ix[j],i1=ix[j+1],i2=ix[j+2],q0=P[i0],q1=P[i1],q2=P[i2];
    const x0=q0[0],x1=q1[0],x2=q2[0],y0=q0[1],y1=q1[1],y2=q2[1];
    const l=Math.max(0,Math.floor(Math.min(x0,x1,x2))),r=Math.min(W,Math.ceil(Math.max(x0,x1,x2)));
    const t=Math.max(0,Math.floor(Math.min(y0,y1,y2))),b=Math.min(H,Math.ceil(Math.max(y0,y1,y2)));
    if(r<=l||b<=t)continue;
    const dx=x1-x0,ex=x2-x0,dy=y1-y0,ey=y2-y0,d=dx*ey-dy*ex;
    if(Math.abs(d)<1e-8)continue;
    const ux=ey/d,uy=-ex/d,vx=-dy/d,vy=dx/d;
    const k0=i0*5,k1=i1*5,k2=i2*5;
    const b0=values[k0+4],b1=values[k1+4]-b0,b2=values[k2+4]-b0;
    const di=1/Math.max(1e-7,Math.hypot(b1*ux+b2*vx,b1*uy+b2*vy)*ratio);
    const ink=color[a.W[i0]],z1=q1[2]-q0[2],z2=q2[2]-q0[2];
    const zs=ratio*(Math.abs(z1*ux+z2*vx)+Math.abs(z1*uy+z2*vy));
    for(let y=t;y<b;y++){
      let u=(l+.5-x0)*ux+(y+.5-y0)*uy,v=(l+.5-x0)*vx+(y+.5-y0)*vy;
      for(let x=l,index=y*W+l;x<r;x++,index++,u+=ux,v+=vx){
        if(u<-.00001||v<-.00001||u+v>1.00001)continue;
        let z=q0[2]+u*z1+v*z2;if(z<=Z[index]||z>det)continue;
        let edge=(b0+b1*u+b2*v)*di;
        if(s.wire&&edge>1.13&&z<det-zs)continue;
        Z[index]=z;
        let q=index*4;rgba[q+3]=255;
        let fu=1-u-v,outline=s.wire||z>=det-zs?1:.87*(1-smooth((edge/width-.18)/.72));
        let shine=(1-smooth((Math.abs(edge-1.16)-.1)/.73))*(fu*values[k0+3]+u*values[k1+3]+v*values[k2+3]);
        for(let k=0;k<3;k++)rgba[q+k]=mix(mix(fu*values[k0+k]+u*values[k1+k]+v*values[k2+k],255,shine),ink[k],outline)
      }
    }
  }
  ctx.putImageData(img,0,0)
}
