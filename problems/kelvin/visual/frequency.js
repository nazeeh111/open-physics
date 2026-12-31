/* A section through the reduced frequency cube. All coordinates are thousandths.
   The map reports lower estimates for the continuum Jacobi form, not eigenvalues. */
const nodeShifts=/*SHIFTS*/;
const probe={q:[625,310,170]};
const anchors=[
 ['Origin',[0,0,0]],['Long wave',[10,0,0]],['Oblique',[625,310,170]],['Near the seam',[720,540,0]],['Corner',[1000,1000,1000]]
];
function regionData(v){
  const norm2=v.reduce((a,x)=>a+x*x,0),q=v.map(z=>z/1000),s=Math.sqrt(norm2)/1000;
  const r2=Math.PI*Math.PI/4*norm2/1e6;
  if(!norm2)return {s,kind:'Translation',formula:'Kernel',value:0,note:'A common translation costs no area. Once those three directions are removed, the other admissible motions in this sector have positive cost.'};
  if(norm2>=810000){
    const j=q.map(v=>Math.min(7,Math.floor(v*8))),t=q.map((x,i)=>8*x-j[i]);
    let lam=0,n=0;
    for(let a=0;a<8;a++){
      const w=t.reduce((w,x,i)=>w*(((a>>i)&1)?x:1-x),1);
      const key=j.map((x,i)=>x+((a>>i)&1)).sort((x,y)=>x-y).join('');
      const charge=nodeShifts[key];
      if(!charge)throw Error('Missing grid charge '+key);
      lam+=w*charge/1000;n+=w>1e-13;
    }
    const loss=.084*t.reduce((s,x)=>s+x*(1-x),0);
    const bound=lam-.037-loss;
    return {s,kind:'Outer boxes',formula:'8 corners',value:.21,lam,loss,bound,n,note:'The eight corners give a weighted shift of '+lam.toFixed(5)+'. Subtract 0.037 for geometry and '+loss.toFixed(5)+' for interpolation. Every outer box retains a lower bound of 0.21.'};
  }
  if(r2<=.016**2)return {s,kind:'Long waves',formula:'|k|² / 1,000',value:r2/1000,note:'The sharper estimate near zero applies in every direction. One cycle along the wave direction spans '+(2/s).toLocaleString('en-US',{maximumFractionDigits:2})+' primitive blocks.'};
  if(v.filter(Boolean).length===1)return {s,kind:'Axial waves',formula:'|k|² / 40,000',value:r2/40000,note:'On a coordinate axis two reflections separate the motions. A polynomial sign test supplies a stronger estimate here.'};
  const t=s/.9,u=.201+1.002*t-.203*t*t,w=t/u;
  return {s,t,u,w,kind:'Inner rays',formula:'|k|² / 200,000',value:r2/200000,note:'The even weight '+u.toFixed(4)+' times the odd weight '+w.toFixed(4)+' equals the relative radius '+t.toFixed(4)+' before rounding. This preserves the unknown cross term exactly.'};
}
function sectionGraphic(v){
  const [x,y,z]=v.map(a=>a/1000),left=34,top=20,width=260;
  const rx=x=>left+x*width,ry=y=>top+width*(1-y);
  const a=Math.sqrt(Math.max(0,.81-z*z));
  const line=(x,y,u,w,c,sz=1,d='')=>'<path d="M'+rx(x)+' '+ry(y)+' L'+rx(u)+' '+ry(w)+'" fill="none" stroke="'+c+'" stroke-width="'+sz+'" '+d+'/>';
  const label=(x,y,s,anchor='middle')=>'<text x="'+x+'" y="'+y+'" fill="#405654" font-size="11" font-weight="500" text-anchor="'+anchor+'">'+s+'</text>';
  let g='<svg viewBox="0 0 320 313" role="img" aria-label="Positive octant of frequency space at q z '+z.toFixed(3)+'. Selected q x '+x.toFixed(3)+' and q y '+y.toFixed(3)+'."><defs><clipPath id="outerzone"><rect x="34" y="20" width="260" height="260"/></clipPath></defs><rect x="34" y="20" width="260" height="260" fill="#faead4"/><g clip-path="url(#outerzone)">';
  for(let c=1;c<8;c++){
    g+=line(c/8,0,c/8,1,'#d5af78',.8)+line(0,c/8,1,c/8,'#d5af78',.8);
  }
  for(let j=0;j<=8;j++)for(let k=0;k<=8;k++){
    g+='<circle cx="'+rx(j/8)+'" cy="'+ry(k/8)+'" r="1.8" fill="#ae6717"/>';
  }
  if(a>0){
    g+='<circle cx="'+rx(0)+'" cy="'+ry(0)+'" r="'+width*a+'" fill="#d9edeb" stroke="#156979" stroke-width="1.6"/>';
    for(let k=0;k<=18;k++){
      const t=Math.atan(k/18);for(let h of [t,Math.PI/2-t])g+=line(0,0,a*Math.cos(h),a*Math.sin(h),'#9dcac6',.65);
    }
    for(let k=1;k<7;k++)g+='<circle cx="'+rx(0)+'" cy="'+ry(0)+'" r="'+width*a*k/7+'" stroke="#b1d4cf" stroke-width=".6" fill="none"/>';
  }
  g+='</g><rect x="34" y="20" width="260" height="260" stroke="#839d9a" stroke-width=".75" fill="none"/>';
  g+=line(0,y,x,y,'#163c40',1.25,'stroke-dasharray="3 3"')+line(x,0,x,y,'#163c40',1.25,'stroke-dasharray="3 3"');
  g+='<g transform="translate('+rx(x)+' '+ry(y)+')"><circle r="7" fill="white" stroke="#183b3d" stroke-width="1.6"/><circle r="3.2" fill="#183b3d"/></g>';
  for(let t of [0,.5,1])g+=label(rx(t),297,t)+label(23,ry(t)+4,t,'end');
  return g+label(rx(.5),311,'qₓ')+label(12,12,'qᵧ')+label(rx(1),12,'qz = '+z.toFixed(3),'end')+'</svg>';
}
function frequencySection(){
  return '<section class="zone"><div class="zhead"><h2>Can a longer wave lower the area?</h2><span>Conditional theorem</span></div>'+
    '<p>Test a displacement with any combination of three frequencies. The smooth proof uses two overlapping calculations. Both depend on the stated geometric inputs for Jeong’s equilibrium.</p>'+
    '<div class="zoneBody"><div><div id="zoneMap" title="Drag to change q x and q y"></div><div class="zoneKey"><span>Inner rays</span><span>Outer boxes</span></div></div>'+
    '<div class="zoneTools"><div class="zonePresets">'+anchors.map(([name],i)=>'<button id="anchor'+i+'">'+name+'</button>').join('')+'</div>'+
    ['x','y','z'].map((tag,i)=>'<div class="qline"><label for="freq'+i+'">q<sub>'+tag+'</sub></label><input id="freq'+i+'" type="range" min="0" max="1000" step="1"><output id="fq'+i+'"></output></div>').join('')+
    '<div id="zoneValue" aria-live="polite"></div></div></div>'+
    '<p class="zoneFoot">The map shows a slice in the positive octant. Reflections cover negative components. Grid lines illustrate the two methods. The numbers below the sliders are conservative lower estimates per unit squared surface norm, rounded for display. They are separate from the simulated wave costs.</p></section>';
}
function refreshFrequency(){
  const q=probe.q,o=regionData(q);
  $('#zoneMap').innerHTML=sectionGraphic(q);
  q.forEach((v,i)=>{$('#freq'+i).value=v;$('#fq'+i).textContent=(v/1000).toFixed(3)});
  anchors.forEach(([n,v],i)=>$('#anchor'+i).setAttribute('aria-pressed',String(v.every((x,k)=>q[k]===x))));
  const e=o.value===0?'0':o.value>.01?o.value.toFixed(2):o.value.toExponential(3).replace('e-','e−');
  $('#zoneValue').innerHTML='<div><span>'+o.kind+'</span><span>|q| = '+o.s.toFixed(4)+'</span></div><div class="znum">'+e+'<small>'+o.formula+'</small></div><p>'+o.note+'</p>';
}
function bindFrequency(){
  for(let i=0;i<3;i++)$('#freq'+i).oninput=e=>{probe.q[i]=+e.target.value;refreshFrequency()};
  anchors.forEach(([n,q],i)=>$('#anchor'+i).onclick=()=>{probe.q=q.slice();refreshFrequency()});
  const plot=$('#zoneMap');let active=false;
  const move=e=>{
    if(!active)return;
    const r=plot.getBoundingClientRect(),X=(e.clientX-r.left)*320/r.width,Y=(e.clientY-r.top)*313/r.height;
    const clamp=a=>Math.min(1000,Math.max(0,Math.round(1000*a)));
    probe.q[0]=clamp((X-34)/260);probe.q[1]=clamp((280-Y)/260);refreshFrequency();
  };
  plot.onpointerdown=e=>{active=true;plot.setPointerCapture(e.pointerId);move(e)};
  plot.onpointermove=move;plot.onpointerup=plot.onpointercancel=plot.onlostpointercapture=()=>{active=false};
  refreshFrequency()
}

