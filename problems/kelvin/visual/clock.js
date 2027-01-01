/* Entries are billionths of the total rate. Rows are equal-probability
   exponential time intervals. Columns index the chi-five radius bands. */
const clockData=/*CLOCK_DATA*/;
const clockModes={fixed:'Fixed',balanced:'Balanced',free:'Transport'};
const clockProbe={mode:'free',time:17,radius:21,peak:true};
const clockTimes=Array.from({length:50},(_,i)=>-Math.log1p(-i/50));
clockData.fixed=Array.from({length:50},()=>Array(50).fill(20000000));

function clockSection(){
  const modes=Object.entries(clockModes).map(([id,name])=>'<button id="clock-'+id+'">'+name+'</button>').join('');
  const slider=(id,label)=>'<div class="clockLabel"><label for="'+id+'">'+label+' <span id="'+id+'Band"></span></label>'+
    '<output id="'+id+'Value" for="'+id+'"></output></div><input id="'+id+'" type="range" min="1" max="50" step="1">';
  return '<section class="clock"><div class="clockHead"><h2>Which radii matter as the clock runs?</h2>'+
    '<div class="segment" role="group" aria-label="Clock rates">'+modes+'</div></div>'+
    '<p>The lower bound uses a race between cells. The fraction of a ball inside a cell contributes to its clock rate. Fixed rates give all 50 radius bands a 2% share each. Both other schedules favor smaller balls early and larger balls later.</p>'+
    '<div class="clockBody"><div class="clockPlot">'+
    '<div class="clockVertical"><span>Early</span><span>Time</span><span>Late</span></div>'+
    '<div id="clockMap" role="img"><div id="clockTiles"></div><div id="clockRow"></div><div id="clockMark"></div></div>'+
    '<div class="clockHorizontal"><span>Small</span><span>Radius</span><span>Large</span></div></div>'+
    '<div class="clockTools">'+slider('clockTime','Time interval')+
    '<div class="clockLabel"><span>Share by radius <span id="clockScale"></span></span><span class="clockKey">Fixed 2%</span></div>'+
    '<div id="clockBars"></div>'+slider('clockRadius','Radius band')+
    '<div class="clockResult"><div id="clockShare" aria-live="polite"></div><button id="clockPeak" class="textbutton">Select peak</button></div>'+
    '<p id="clockCost"></p></div></div>'+
    '<p class="clockFoot">Drag on the grid to inspect a square. Darker squares carry more weight. The time slider follows the peak. Each axis uses 50 equal-probability intervals in its original distribution. Endpoints are rounded. Radius 1 is the radius of a ball of volume one.</p></section>';
}

function clockTiles(matrix){
  // Common thresholds for all three maps. Group equal colors into paths
  // so dragging a cursor need not recreate 2,500 individual SVG elements.
  const palette=['#edf4f2','#dcecea','#c0dfdb','#8ecbc3','#57ada9','#2e8888','#15656f','#093e48'];
  const edges=[.1,.5,1,2,5,10,20]; // Percent of the current row.
  const paths=palette.map(()=>[]);
  matrix.forEach((row,i)=>row.forEach((v,j)=>{
    const level=edges.filter(x=>v>=x*1e7).length;
    paths[level].push('M'+j+' '+i+'h1v1h-1Z');
  }));
  return '<svg viewBox="0 0 50 50" aria-hidden="true" shape-rendering="crispEdges">'+
    paths.map((p,i)=>p.length?'<path fill="'+palette[i]+'" d="'+p.join('')+'"/>':'').join('')+'</svg>';
}

function clockBars(row,j,time){
  // Compare all three schedules at the same vertical scale for this time.
  const max=Math.max(...clockData.free[time],...clockData.balanced[time])/1e7;
  const ceiling=[5,10,20,40,80,100].find(x=>x>=max);
  $('#clockScale').textContent='0–'+ceiling+'%';
  const y=v=>90-84*v/ceiling;
  const bars=row.map((value,k)=>{
    const top=y(value/1e7);
    return '<rect x="'+(k*8+1)+'" y="'+top+'" width="6" height="'+(90-top)+'" fill="'+(k===j?'#102f34':'#60aaa7')+'"/>';
  });
  return '<svg viewBox="0 0 400 94" preserveAspectRatio="none" role="img" aria-label="Shares for the selected time, from zero to '+ceiling+' percent">'+
    '<rect x="'+j*8+'" y="3" width="8" height="87" fill="#e1eeec"/>'+bars.join('')+
    '<path d="M0 '+y(2)+'H400" stroke="#163e45" stroke-dasharray="4 3" stroke-width="1.3"/>'+
    '<path d="M0 90H400" stroke="#92aca8"/></svg>';
}

function clockUpdate(){
  const s=clockProbe,a=clockData[s.mode],row=a[s.time];
  if(s.peak&&s.mode!=='fixed')s.radius=row.indexOf(Math.max(...row));
  const j=s.radius,v=row[j],share=v/1e7;
  for(const [id,k,cuts] of [['clockTime',s.time,clockTimes],['clockRadius',j,clockData.radii]]){
    const lo=cuts[k].toFixed(3),range=k===49?'≥ '+lo:lo+' – '+cuts[k+1].toFixed(3);
    $('#'+id).value=k+1;
    $('#'+id).setAttribute('aria-valuetext',(k+1)+' of 50, '+range);
    $('#'+id+'Band').textContent=(k+1)+' / 50';
    $('#'+id+'Value').textContent=range;
  }
  $('#clockRow').style.top=2*s.time+'%';
  $('#clockMark').style.top=(2*s.time+1)+'%';
  $('#clockMark').style.left=(2*j+1)+'%';
  const pct=share.toFixed(share<.1?3:2)+'%';
  const ratio=share/2;
  $('#clockMap').setAttribute('aria-label',clockModes[s.mode]+' rates, time interval '+(s.time+1)+', radius band '+(j+1)+', share '+pct);
  $('#clockBars').innerHTML=clockBars(row,j,s.time);
  const sum=a.reduce((acc,r)=>acc+r[j],0)/1e9;
  $('#clockShare').innerHTML='<strong>'+pct+'</strong> of the rate · '+ratio.toFixed(ratio<.1?3:2)+'× fixed'+
    '<span>Column sum '+sum.toFixed(3)+'</span>';
  $('#clockPeak').hidden=s.mode==='fixed'||s.peak;
}

function clockMode(mode){
  clockProbe.mode=mode;
  for(const id of Object.keys(clockModes)){
    const button=$('#clock-'+id);
    button.setAttribute('aria-pressed',String(mode===id));button.className=mode===id?'current':'';
  }
  const a=clockData[mode];
  $('#clockTiles').innerHTML=clockTiles(a);
  const sums=a[0].map((_,j)=>a.reduce((n,row)=>n+row[j],0)/1e9);
  $('#clockCost').textContent=mode==='free'?
    'Each row sums to 1. Column sums range from '+Math.min(...sums).toFixed(3)+' to '+Math.max(...sums).toFixed(3)+'. Changing the average mixture incurs a radial transport cost in the bound.':
    mode==='balanced'?'Each row and column sums to 1. The rates change, but averaging over the ringing time restores the Gaussian mixture.':
    'Every row is identical. Each radius band contributes 2% throughout the race, so the mixture stays Gaussian at every instant.';
  clockUpdate();
}

function bindClock(){
  const s=clockProbe;
  for(const mode of Object.keys(clockModes))$('#clock-'+mode).onclick=()=>clockMode(mode);
  $('#clockTime').oninput=e=>{s.time=+e.target.value-1;s.peak=true;clockUpdate()};
  $('#clockRadius').oninput=e=>{s.radius=+e.target.value-1;s.peak=false;clockUpdate()};
  $('#clockPeak').onclick=()=>{s.peak=true;clockUpdate();$('#clockRadius').focus({preventScroll:true})};
  const map=$('#clockMap');
  let active=false;
  const bin=x=>Math.max(0,Math.min(49,Math.floor(50*x)));
  const move=e=>{
    if(!active)return;
    const rect=map.getBoundingClientRect();
    s.time=bin((e.clientY-rect.top)/rect.height);
    s.radius=bin((e.clientX-rect.left)/rect.width);
    s.peak=false;clockUpdate();
  };
  map.onpointerdown=e=>{active=true;map.setPointerCapture(e.pointerId);move(e)};
  map.onpointermove=move;
  map.onpointercancel=map.onlostpointercapture=map.onpointerup=()=>{active=false};
  clockMode(s.mode);
}
