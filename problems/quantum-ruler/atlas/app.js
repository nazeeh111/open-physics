"use strict";
const view = document.getElementById('main');
const save = document.getElementById('save');
const $ = s=>document.getElementById(s);
const n = x=>(''+x).split('/').map(Number).reduce((a,b)=>a/b);
const agentRoot = 'https://github.com/nazeeh111/quantum-ruler';
const version='1.0.0';
const record = typeof RECORDS === 'undefined' ? null : RECORDS;
const ref = record?.reference;
let route = '', exported = null;
const pick = { temp:0, assumptions:0, b:2, c:3, net:0, cut:10, placement:5, tilt:22, chill:50, overlap:2,
  oxideTemp:0, response:2, retention:4, strict:true, wave:8, probe:1 };
const dash='—';
const materialRoutes = ['plateau','ising','yb','line-scan','pair-map','thermal','series','change','vanadate','levels','pair-heat','dimpy','diamond','kybse2','kcuf3','bpcb','copper','cftd','sr2cuo3','germanium','routing','echo','sweep','bridges','nuclei','gradient'];
const flo = (x,d=2)=>(Math.floor(n(x)*10**d)/10**d).toFixed(d);
const pc = (x,d=1)=>flo(100*n(x),d)+'%';
const join = items=>items.join('');
const label = (txt,type='')=>`<span class="tag ${type}">${txt}</span>`;
const note = (doc,name='Read the proof')=>`<a class="external" href="${agentRoot}/blob/v${version}/docs/${doc}.md">${name} ↗</a>`;
const source = (url,txt)=>`<a class="external" href="${url}">${txt} ↗</a>`;
const keyval = (name,value)=>`<div class="line"><dt>${name}</dt><dd>${value}</dd></div>`;
const metric = (name,value,unit='')=>`<div><dt>${name}</dt><dd>${value} <span>${unit}</span></dd></div>`;
const panel = (title,body,tag='',className='')=>`<section class="panel ${className}"><div class="head"><h2>${title}</h2>${tag}</div>${body}</section>`;
const title = (text,detail,flag='')=>`${studyLinks()}<div class="heading"><div><h1>${text}</h1><p>${detail}</p></div>${flag}</div>`;
const tagModel = label('Model bound','amber');
const table = (head,rows)=>`<div class="table-wrap"><table><thead><tr>${join(head.map(x=>`<th>${x}</th>`))}</tr></thead><tbody>${join(rows.map(row=>`<tr>${join(row.map(x=>`<td>${x}</td>`))}</tr>`))}</tbody></table></div>`;
const select = (id,txt,options,idx)=>`<label class="field">${txt}<select id="${id}">${join(options.map((s,i)=>`<option value="${i}" ${i===idx?'selected':''}>${s}</option>`))}</select></label>`;
const text = (x,y,t,anchor='middle',cls='')=>`<text x="${x}" y="${y}" text-anchor="${anchor}" class="${cls}">${t}</text>`;
const line = (x1,y1,x2,y2,stroke='var(--rule)',w=1)=>`<line x1="${x1}" x2="${x2}" y1="${y1}" y2="${y2}" stroke="${stroke}" stroke-width="${w}"/>`;
const dot = (x,y,r,fill='var(--data)')=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}"/>`;
const svg = (w,h,t,hint)=>`<svg role="img" aria-label="${hint}" width="100%" viewBox="0 0 ${w} ${h}">${t}</svg>`;

function ruler(width,h){
  const w=Math.max(248,Math.floor(width)), x0=11,full=w-22,count=Math.max(210,h),dx=full/(count-1);
  const ink='var(--data)', edge='#b5b5b5', base='#dddddd';
  let z='',ticks='';
  for(let j of [0,1]) z+=line(x0,43+30*j,x0+full,43+30*j,edge,1);
  for(let i=0;i<count;i++){
    const x=x0+dx*i, lit=i<h;
    if(lit) z+=line(x,43,x,73,'#363636',Math.min(1.15,dx*.54));
    else if(i%3===0) z+=line(x,43,x,73,base,1);
    for(let y of [43,73])z+=dot(x,y,Math.min(1.7,dx*.38),lit?ink:edge);
    if(i%5===0)ticks+=line(x,87,x,i%30===0?98:92,i<h?'#3c3c3c':edge);
    if(i%30===0 && (w>=440||i%60===0))ticks+=text(x,115,i+1,i===0?'start':'middle');
  }
  if(h){
    let end=x0+(h-1)*dx;
    z+=line(x0,26,end,26,ink)+line(x0,22,x0,30,ink)+line(end,22,end,30,ink);
    for(let y of [43,73])z+=line(x0,y,end,y,ink,1.25);
    const t=h===1?'1 rung':h+' rungs';
    if(h*dx>115)z+=text((x0+end)/2,15,t,'middle','blue');
    else z+=text(end+8,29,t,'start','blue');
  }else z+=text(10,18,'No rectangle certified','start');
  return svg(w,123,z+ticks+text(w-3,115,String(count),'end'),`Two ladder legs. The first ${h} of ${count} rungs illustrate the lower bound.`);
}

function plot(width,pts,mark,xs,ys,opts={}){
  const w=Math.max(235,Math.floor(width)), h=192, right=w-15, left=37;
  const sx=v=>left+(right-left)*(v-xs[0])/(xs.at(-1)-xs[0]);
  const sy=v=>160-144*v/ys.at(-1);
  const ink='var(--data)';
  let a='';
  if(opts.band){
    const [b0,b1]=opts.band;
    a+=`<rect x="${sx(b0)}" y="16" width="${sx(b1)-sx(b0)}" height="144" fill="#e1e1e1"/>`;
  }
  for(const v of ys) a+=line(left,sy(v),right,sy(v))+text(left-9,sy(v)+4,v,'end');
  for(const v of xs)a+=text(sx(v),183,v);
  if(opts.threshold!==undefined) a+=line(left,sy(opts.threshold),right,sy(opts.threshold),'var(--warn)',1);
  if(opts.line){
    const path=pts.map(([x,y])=>sx(x)+','+sy(y)).join(' ');
    a+=`<polyline points="${path}" stroke="${ink}" stroke-width="2.15" fill="none" stroke-linejoin="round"/>`;
  }
  pts.forEach(([x,y,hi],i)=>{
    const xx=sx(x), yy=sy(y);
    if(hi!==undefined){
      a+=line(xx,yy,xx,sy(hi),i===mark?'#000000':ink,2);
      for(const h0 of [yy,sy(hi)])a+=line(xx-5,h0,xx+5,h0,i===mark?'#080808':ink,2);
    }
    if(!opts.line||i===mark){
      if(i===mark) a+=dot(xx,yy,7,'#080808')+dot(xx,yy,5,'#ffffff');
      else a+=dot(xx,yy,3.6);
    }
  });
  return svg(w,h,a,opts.alt);
}

function scene(holder,draw){
  const el=$(holder);
  if(el) el.innerHTML=draw(el.getBoundingClientRect().width);
}

function dimpy(){
  view.innerHTML=title('DIMPY','Must a single entangled group span both chains?',tagModel)+`<div class="layout">
  ${panel('Minimum shared block',`<dl class="metrics" id="span" aria-live="polite"></dl>
    <figure id="ladder" class="art"></figure>
    <p id="reading"></p>`,label('Two-leg ladder'),'major')}
  ${panel('Model settings',`
    <div class="range-label"><label for="temp">Temperature</label><output id="temp-value" for="temp"></output></div>
    <input id="temp" type="range" min="0" max="${record.ladder[0].rows.length-1}" step="1" value="${pick.temp}">
    <div class="seg" id="temps">${join([70,100,1500,3000].map(v=>`<button data-temp="${v}">${v===70?'70 mK':v===100?'100 mK':v===1500?'1.5 K':'3 K'}</button>`))}</div>
    ${select('model','Extra interactions',['Ideal ladder','Leg anisotropy only','Anisotropy + 4.5 μeV / spin','Anisotropy + 10 μeV / spin'],pick.assumptions)}
    <p id="terms" class="small"></p>`,'','settings')}
  ${panel('Temperature dependence',`<figure id="series"></figure><p class="small">Temperature in kelvin. The line joins computed lower bounds at sampled temperatures. A zero means the test is inconclusive.</p>`,'<span class="small">Rungs</span>')}
  ${panel('What the bound means',`<p id="model-reading"></p><dl id="facts" class="facts"></dl>${note('geometry','Shape theorem')}`)}
  ${panel('What the spectra establish',`<p>A rotationally invariant state with separable legs fits the two selected peak constraints. Its extra signal is testable. The published channel maps lack the matched weights and coverage limits needed for the direct test here.</p>
    <p>At 100 mK, the fitted peak shape and the ideal model together leave at least <strong>${pc(ref.dimpy.pole.outside_pole_fraction_lower,2)}</strong> of the energy-weighted odd signal at π outside the peak. A 6.34% shift in the permitted ratio could erase this bound.</p>
    <div class="links"><a class="external" href="#scans">Test both channels</a><a class="external" href="#both-sides">Count spins on each leg</a><a class="external" href="#limits">See the counterexample</a>${source(ref.sources.dimpy[0],'Channel maps')}${source(ref.sources.dimpy[2],'Peak fit')}${note('pole','Moment calculation')}</div>`,label('Direct test open','amber'))}
  ${panel('Reduced pairs',`<p>Concurrence runs from 0 to 1. Positive values certify that two spins remain entangled when all other spins are discarded.</p><dl class="facts" id="pairs"></dl><p class="small">A zero lower bound leaves the question open. For the ideal zero-field fit the <a href="#pair-map">two-spin map</a> rules out entanglement beyond the nearest neighbors.</p>`)}
  </div>`;
  const update=()=>{
    const scenario=record.ladder[pick.assumptions], data=scenario.rows, row=data[pick.temp];
    const [mk,h,p,length,depth,run,share,delta,rung,leg,sixty]=row;
    const kelvin=(mk/1000).toFixed(3).replace(/0$/,'');
    exported={material:'DIMPY',kind:'model',temperature_mK:mk,dm_limit_meV:scenario.dm,
      other_meV_per_spin:scenario.other,rectangle_columns:h,nominal_span_nm:length,
      common_rung_fraction:p,depth_lower:depth,rectangle_fraction:share,
      maximum_energy_excess:delta,crossing_run_sites:run,rung_concurrence:rung,
      leg_concurrence:leg,window_64_fraction:sixty, sources:ref.sources.dimpy};
    $('temp').value=pick.temp;
    $('temp-value').value=kelvin+' K';
    $('temp').setAttribute('aria-valuetext',kelvin+' kelvin');
    document.querySelectorAll('[data-temp]').forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.temp)===mk));
    $('terms').textContent=pick.assumptions===0?'Zero field, equilibrium and two isotropic exchanges. The quoted exchange intervals are treated as hard limits.':
      'Sensitivity case. A common anisotropy axis, at most 0.026 meV per leg bond, plus '+n(scenario.other)*1000+' μeV per spin for other terms. These are illustrative caps.';
    $('span').innerHTML=metric('Rungs in one group',h||dash,h?'rungs':'')+metric('Spins in block',h?2*h:dash)+metric('Nominal span',h?n(length).toFixed(2):dash,h?'nm':'');
    $('reading').textContent=h>1?
      'In every product decomposition, some components must put both legs of '+h+' consecutive rungs in a single factor. The position can vary.':
      h?'The chains cannot be independent. This test only guarantees a single joined rung.':
      'These assumptions do not exclude independent chains. A weaker certificate need not mean less entanglement.';
    $('model-reading').textContent=h?'At least '+pc(p)+' of rung partners share a factor, averaged over positions and components. The dark block illustrates a guaranteed size. Its location can vary.':'No positive lower bound survives. The model remains compatible with larger groups.';
    $('facts').innerHTML=keyval('Depth, at least',depth+' spins')+
      keyval('64-rung windows joined',pc(sixty))+keyval('Longest required run',run?run+' sites':dash);
    $('pairs').innerHTML=keyval('Mean leg concurrence, at least',flo(leg,4))+
       keyval('Mean rung concurrence, at least',flo(rung,4))+
       keyval('Short diagonals',pick.assumptions===0?'Separable':'Open');
    scene('ladder',w=>ruler(w,h));
    scene('series',w=>plot(w,data.map(v=>[v[0]/1000,v[1]]),pick.temp,
      w<460?[0,1,2,3]:[0,.5,1,1.5,2,2.5,3],[0,50,100,150,200],{line:true,alt:'Lower bound on the number of rungs in a common entangled group by temperature'}));
  };
  $('temp').oninput=e=>{pick.temp=Number(e.target.value);update()};
  $('model').onchange=e=>{pick.assumptions=Number(e.target.value);update()};
  $('temps').onclick=e=>{
    if(e.target.dataset.temp){pick.temp=record.ladder[0].rows.findIndex(v=>v[0]===Number(e.target.dataset.temp));update()}
  };
  update();
  return update;
}

function bpcb(){
  const entries=ref.bpcb.settings;
  view.innerHTML=title('BPCB','Do two neighboring rungs stay genuinely entangled through the critical field?',tagModel)+`<div class="layout">
  ${panel('Rung concurrence',`<dl id="fieldRead" class="metrics" aria-live="polite"></dl>
    <figure id="fields"></figure><p class="small">Applied field in tesla at 0.35 K. The shaded band marks the reported zero-temperature critical field, 6.66 ± 0.06 T. Points are model floors.</p>`,label('Lower bound'))}
  ${panel('Measured conditions',`<div id="runs" class="choices">${join(entries.map((r,i)=>`<button data-run="${i}"><span>${n(r.field_T).toFixed(2)} T</span><span>${n(r.temperature_K).toFixed(2)} K</span><span>≥ ${flo(r.mean_concurrence_lower,3)}</span></button>`))}</div><p class="small">Select a field and temperature to inspect the result.</p>`)}
  ${panel('Four spins after discarding the rest',`<p id="genuine"></p><dl class="facts" id="gmeData"></dl>
    <p class="small">The four-spin weight bounds how much of the reduced state must remain after removing every possible mixture of states split across the seven bipartitions. At 17 T, axial symmetry gives an extrapolated upper limit below 0.0033%.</p>
    <div class="links"><a href="#plaquette" class="external">Test four spins</a>${note('plaquettes','Proof')}</div>`)}
  ${panel('A second fit',`<p id="twist"></p>
    <p>High-resolution spectra resolve an anisotropy. One proposed model twists the exchanges in opposite directions on the two legs. We allowed any common axis. Several mechanisms fit the measured splitting.</p>
    <div class="links">${source(ref.sources.bpcb[3],'Anisotropy fit')}${note('twists','Angle bounds')}</div>`)}
  ${panel('What changes with field',`<p>The model rules out separable rungs from 6 to 7 T at 0.35 K. The bound survives the onset of magnetization. At this finite temperature the system crosses the field of the zero-temperature transition.</p>
    <p>At 17 T and the same temperature the model gives a concurrence <strong>below 0.000017</strong>. This high-field value is an extrapolation. The intermediate lower bounds alone could not establish a decrease.</p>
    <div class="links">${source(ref.sources.bpcb[0],'Neutron data')}${source(ref.sources.bpcb[1],'Exchange fit')}${note('thermal','Proof')}</div>`)}
  ${panel('Model assumptions',`<p>Two isotropic exchanges, thermal equilibrium and field along the b axis. Energy scales in kelvin divide by Boltzmann’s constant.</p><dl class="facts">${keyval('Leg exchange','3.51–3.57 K')}${keyval('Rung exchange','12.61–12.73 K')}${keyval('Magnetic g factor','2.13–2.19')}</dl>`)}
  </div>`;
  const update=()=>{
    const e=entries[pick.b];
    const alt=pick.b<5?ref.bpcb.anisotropic[pick.b+1]:null;
    exported={...e,alternative_fit:alt,high_field:ref.bpcb.high_field,sources:ref.sources.bpcb};
    $('genuine').textContent=e.four_spin_test==='excluded'?
      'Every adjacent four-spin state in the uniform model is genuinely entangled. No mixture of independent pieces can explain even the four spins left after tracing out all the others.':
      'Rung pairs remain entangled in this model. The four-spin test at this temperature is inconclusive.';
    $('gmeData').innerHTML=keyval('Four-spin weight, at least',pc(e.four_spin_weight_lower,2))+
      keyval('Exclusion margin',e.biseparable_margin_K+' K / spin');
    $('twist').textContent=alt?'The anisotropic model gives a four-spin weight of at least '+pc(alt.four_spin_weight_lower,2)+' here. An extra energy cost of '+flo(alt.biseparable_margin_K,6)+' K per spin nearly exhausts the margin.':
      'The anisotropic calculation covers only temperatures up to 0.35 K.';
    document.querySelectorAll('[data-run]').forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.run)===pick.b));
    $('fieldRead').innerHTML=metric('At least',flo(e.mean_concurrence_lower,4))+metric('Field',n(e.field_T).toFixed(2),'T')+metric('Temperature',n(e.temperature_K).toFixed(2),'K');
    scene('fields',w=>plot(w,entries.slice(0,5).map(e=>[n(e.field_T),n(e.mean_concurrence_lower)]),
       pick.b,[6,6.25,6.5,6.75,7],[0,.2,.4,.6,.8],{band:[6.6,6.72],alt:'Model lower bounds on concurrence at five fields, 0.35 K'}));
  };
  $('runs').onclick=e=>{let button=e.target.closest('button');if(button){pick.b=Number(button.dataset.run);update()}};
  update();return update;
}

function lowEnergySamples(width,samples){
  const w=Math.max(width,240), left=38,right=w-17,x=t=>left+(right-left)*(t-.165)/.07;
  const y=v=>15+154*(.5-v)/.7;
  let art='';
  for(const value of [-.2,0,.2,.4]){
    art+=line(left,y(value),right,y(value),value?'var(--rule)':'var(--text)')+text(left-8,y(value)+4,value,'end');
  }
  for(const value of [.17,.19,.21,.23]){
    art+=line(x(value),171,x(value),176)+text(x(value),190,value);
  }
  for(const [i,energy,low,high] of samples.slice(0,5)){
    const xx=x(n(energy)),v=y((n(low)+n(high))/2);
    art+=line(xx,y(n(low)),xx,y(n(high)),'var(--text)',1.3);
    for(const u of [low,high])art+=line(xx-4,y(n(u)),xx+4,y(n(u)),'var(--text)');
    if(i===3){
      art+=`<circle cx="${xx}" cy="${v}" r="5" fill="#fff" stroke="#111" stroke-width="1.7"/>`;
      art+=line(xx+7,v,xx+17,v,'#444')+text(xx+22,v+4,'Row 3','start');
    }else art+=dot(xx,v,3.3,'var(--text)');
  }
  art+=text((left+right)/2,214,'Energy transfer (meV)');
  return svg(w,220,art,'First five processed points with simultaneous intervals. Row 3 at 0.1938 meV lies above both neighboring intervals.');
}

function lineScan(){
  const s=ref.line_scan;
  let err=2,width=0,bad=1,axes=0,shift=0;
  view.innerHTML=title('The copper nitrate scan','Can measurements of one peak rule out groups of three spins?',label('Calibration test'))+`<div class="layout">
    ${panel('What the scan can establish',`<dl class="metrics" id="lsReadout" aria-live="polite"></dl>
      <p class="decision" id="lsDecision"></p>
      <figure id="lsPlot" class="art"></figure>
      <p class="small">First five of 68 processed readings, in inverse meV. Vertical bars use your intensity allowance. Positions show the printed energies. The file contains 24 negative central values. None are clipped.</p>
      <dl id="lsIssues" class="facts"></dl>`,label('0.3 K'),'major')}
    ${panel('Measurement assumptions',`${inputBox('lsGain','Minimum gain in physical units','0.9000')}
      <div class="seg" id="lsPresets">${join(['0.80','0.8894','0.8898','1.00'].map(t=>`<button data-gain="${t}">${t}</button>`))}</div>
      <p class="small">The physical intensity is at least this multiple of the table scale. The published illustrative uncertainty spans both sides of the four-spin threshold.</p>
      ${select('lsErrors','Error allowance per point',s.errors.map(t=>t+' × listed error'),err)}
      ${select('lsWidth','Minimum Gaussian width (σ)',s.widths.map(t=>t+' meV'),width)}
      ${select('lsShift','Energy coordinates',['As tabulated','Allow ±0.0015 meV per point'],shift)}
      ${select('lsBad','Maximum arbitrary readings',['None','One'],bad)}
      ${select('lsAxes','Spin response',['Average of three axes','One axis or unknown weights'],axes)}
      <p class="small">All readings must sample the same momentum response. Allow a width up to 0.050 meV, a center shift up to 0.010 meV and a temperature up to 0.35 K. These limits require verification.</p>`,'','settings')}
    ${panel('Why the calibration matters',`<p>Under the reference assumptions, an independent-dimer model at gain 0.8894 fits all 67 retained points. At a gain of 0.8898, an equal three-axis response requires a group of at least four spins. The locations remain open.</p>
      <p class="small">The reference allows one arbitrary row, three listed errors elsewhere and a minimum width of 0.030 meV. An alternative using four-spin blocks also fits at unit gain. These are possible spin systems for the measured mode.</p>
      <div class="links">${source(s.source,'Source table')}${note('scan','Full proof')}${source(agentRoot+'/blob/v'+version+'/docs/scan.pdf','Preprint')}</div>`)}
    ${panel('What to remeasure',`<p>Recover the low-energy background near 0.194 meV and the width of the main line near 0.4 meV. Measure an absolute intensity standard on the same settings.</p>
      <p class="small">This check can expose an impossible response. Each profile offered here with a positive depth bound also has an explicit thermal example satisfying all 67 retained intervals.</p>
      <div class="links"><a href="#fisher">Test a Fisher density</a><a href="#series">Heating data</a></div>`)}
  </div>`;
  function draw(){
    const index=err+shift*s.errors.length,input=s.inputs[index],raw=$('lsGain').value.trim(),gain=decimal(raw);
    const p=s.profiles[index][width][bad],issues=p.contradictions;
    const selected={status:p.status,contradictions:issues,possible_exceptions:p.possible_exceptions};
    const conflict=p.status==='incompatible';
    const forced=!conflict&&issues.length&&p.possible_exceptions.length===1;
    const marks=issues.map(t=>t.rows.join(' · ')).join(' / ');
    scene('lsPlot',w=>lowEnergySamples(w,input.samples));
    $('lsIssues').innerHTML=keyval('Conflicting row sets',marks||'None found')+
      keyval('Only possible exception',forced?'Row '+p.possible_exceptions[0]:dash)+
      keyval('Gain sufficient to exceed two',p.gain_to_exceed_two?'Above '+p.gain_to_exceed_two:dash);
    save.disabled=true;exported=null;
    $('lsReadout').innerHTML='';
    if(gain===null||gain<0n||gain>unit*11n/10n){
      $('lsDecision').textContent='Use a minimum gain from 0 to 1.10 with up to nine decimal places.';return;
    }
    if(p.exact_slope){
      const [a,b=1n]=p.exact_slope.split('/').map(BigInt),num=a*gain,den=b*unit;
      // Under these profiles D < 8/3 even at the largest accepted gain.
      if(num*3n>=8n*den)throw Error('gain outside the three-spin test');
      const depth=axes?(num>2n*den?3:num>den?2:1):(num>2n*den?4:num*3n>2n*den?2:1);
      Object.assign(selected,{depth_lower:depth,fisher_lower:fmt(num,den,10),four_spin_factor_forced:depth>=4,
        status:depth>1?'conditional':'open',gain_to_exceed_two:p.gain_to_exceed_two});
      $('lsReadout').innerHTML=metric('Depth, at least',depth===1?dash:depth,depth===1?'':'spins')+
        metric('Fisher floor',fmt(num,den,5));
      $('lsDecision').textContent=(depth===4?'Every decomposition needs a group of at least four spins.':
        depth===3?'One spin direction rules out pairs and single spins alone. Groups of three remain open.':
        depth===2?'Single-spin products are excluded. The four-spin test stays open.':
        'This bound leaves even single-spin products open.')+' This is conditional on the selected allowances.';
    }else{
      $('lsReadout').innerHTML=metric('Response check',conflict?'Conflict':'Open');
      $('lsDecision').textContent=p.reason+' No entanglement inference is made.';
    }
    exported={input:{...input,sigma_meV:[s.widths[width],'.05'],gain_lower:raw,bad_rows:bad,response:s.axes[axes]},selected};
    save.disabled=false;
  }
  $('lsPresets').onclick=e=>{if(e.target.dataset.gain){$('lsGain').value=e.target.dataset.gain;draw()}};
  return binder(draw,{lsGain:()=>{},lsErrors:x=>err=+x,lsWidth:x=>width=+x,lsShift:x=>shift=+x,lsBad:x=>bad=+x,lsAxes:x=>axes=+x});
}

function copper(){
  const data=ref.archive.rows;
  view.innerHTML=title('Copper nitrate','How many dimer bonds must carry entanglement?',label('Fit sensitivity','amber'))+`<div class="layout">
  ${panel('What survives calibration error',`<dl id="cuRead" class="metrics" aria-live="polite"></dl>
    <figure id="cuRuler" class="art"></figure><p id="cuText"></p>`,label('0.30 K'))}
  ${panel('Error and cut',`
    ${select('err','Total absolute error on the fitted correlation',ref.copper.map(r=>n(r.absolute_error_cap).toFixed(2)),pick.c)}
    <p class="small" id="errorDesc"></p>
    <div class="range-label"><label for="cut">Bonds crossing the cut</label><output id="cutLabel"></output></div>
    <input id="cut" type="range" min="10" max="20" value="${pick.cut+10}">
    <p class="small">The cut can miss the strongest dimers first. Rates count all original dimers.</p>`)}
  ${panel('Temperature series',`<figure id="curve"></figure>
    <p class="small">Temperature in kelvin. Bars give allowed magnitudes of the negative dot product under the separate fixed scale test. The horizontal line is the pair threshold of 0.25.</p>
    <p>Two reported errors per digitized point, a shared calibration and a 0.40 absolute error cap on the cold fit give positive pair bounds through about 3 K. A separate upper bound gives separable pairs near 7 K if the dimers are equivalent and rotation invariant. A 1.21% shift in the warm-to-peak ratio can erase that conclusion.</p>
    <div class="links">${source(ref.sources.copper_nitrate[0],'Neutron fit')}${source('https://github.com/asche1/EntanglementWitnessesTutorial','Data tables')}${note('matching','Pair protocol')}</div>`)}
  ${panel('What the signal means',`<p>The fitted value −0.9 lies outside the physical range, which stops at −0.75. The error control includes bias and multiple scattering. It is a sensitivity assumption with no confidence level attached.</p>
    <dl class="facts">${keyval('Nominal separation',ref.copper[0].nominal_separation_angstrom+' Å')}${keyval('Energy bins',ref.archive.points)}${keyval('Negative bins retained',ref.archive.negative_bins)}${keyval('Normalized Fisher estimate','2.34 ± 0.47')}</dl>
    <p class="small">The last error includes an illustrative 20% scale term. The scale needs tighter control.</p><div class="links"><a href="#line-scan">Test the 68 readings directly</a></div>`)}
  </div>`;
  const update=()=>{
    const item=record.cut_scan[pick.c][pick.cut], eta=n(item.cut_fraction);
    const f=n(item.singlet_on_cut_lower), fraction=n(item.entangled_fraction_lower);
    const display=Math.round(fraction*1000)/10;
    exported={...item,sources:ref.sources.copper_nitrate};
    $('errorDesc').textContent='Assume an error no larger than '+n(item.absolute_error_cap).toFixed(2)+', including all systematic effects.';
    $('cutLabel').value=Math.round(eta*100)+'%';
    $('cuRead').innerHTML=metric('Entangled across cut',display.toFixed(1)+'%')+metric('Singlet fraction',Math.max(0,Math.floor(f*1000)/10).toFixed(1)+'%')+metric('Bell pairs per dimer',flo(item.ebits_per_dimer_lower,5));
    scene('cuRuler',w=>{
      let s='';
      for(let i=0;i<20;i++){
        const x=(i+.5)*w/20, lit=i<Math.round(fraction*20),cut=i<Math.round(eta*20);
        const col=lit?'var(--data)':cut?'#838383':'#d6d6d6';
        s+=line(x,15,x,48,col,lit?2:1)+dot(x,15,Math.min(w/70,5),col)+dot(x,48,Math.min(w/70,5),col);
      }
      return svg(w,69,s,'Twenty representative dimers. The dark share is the guaranteed fraction across the cut.');
    });
    $('cuText').textContent=(display>0?'At least '+display.toFixed(1)+'% of all dimers must cross this cut and have entangled pair states. The drawing shows the share, without identifying individual pairs.':'No entangled pairs are guaranteed across this cut.')+
      ' The yield assumes many independent copies and ideal local control.';
    scene('curve',w=>plot(w,data.map(r=>[n(r.kelvin),r.lower,r.upper]),-1,[0,2,4,6,8],[0,.2,.4,.6,.8],
      {threshold:.25,alt:'Allowed bond correlation bands at seven temperatures and the 0.25 entanglement threshold'}));
  };
  $('cut').oninput=e=>{pick.cut=Number(e.target.value)-10;update()};
  $('err').onchange=e=>{pick.c=Number(e.target.value);update()};
  update();return update;
}

function net(){
  const entries=ref.cftd;
  view.innerHTML=title('CFTD','Can paths and loops alone explain a square-lattice magnet?',tagModel)+`<div class="layout">
    ${panel('Required branching',`<dl id="netRead" class="metrics" aria-live="polite"></dl><figure id="net" class="art"></figure><p id="netNote"></p>`)}
    ${panel('Experimental settings',`${select('planeChoice','Temperature and model',entries.map(r=>n(r.temperature_K).toFixed(1)+' K · '+(n(r.dm_meV)?'With anisotropy':'Ideal plane')),pick.net)}
      <dl class="facts" id="netFacts"></dl>
      <p class="small">Anisotropy is a stress test of a common axis and a cap of 0.46 meV per bond. The actual interaction pattern may differ.</p>`)}
    ${panel('Why a junction matters',`<p>Group spins by factor. Draw an edge only when neighboring spins share a factor. If every site has at most two edges, the groups can wind and form loops but cannot branch.</p>
      <p>A low enough exchange energy forces some sites to share a factor with at least three of their nearest neighbors. This places a restriction on geometry even when a path may be arbitrarily long.</p>
      <div class="links">${source(ref.sources.cftd[0],'Polarized experiment')}${source(ref.sources.cftd[1],'Earlier fit')}${note('plane','Branching proof')}</div>`)}
    ${panel('Pair entanglement',`<p>Dark junctions show shared membership in an entangled group. Individual bonds in that group may have separable pair states.</p><dl class="facts" id="netPairs"></dl><p class="small">The pair fraction follows separately from the singlet projector averaged over all bonds.</p>`)}
    </div>`;
  const update=()=>{
    const e=entries[pick.net], ok=e.decision==='excluded';
    exported={...e,sources:ref.sources.cftd};
    $('netRead').innerHTML=metric('Sites in branched components',pc(e.sites_in_branched_components_lower))+
        metric('Junction sites',pc(e.junction_sites_lower,2))+metric('Temperature',n(e.temperature_K).toFixed(1),'K');
    $('netFacts').innerHTML=keyval('Coordination','4 nearest neighbors')+keyval('Exchange floor',n(e.j_min_meV).toFixed(2)+' meV')+keyval('Energy upper limit',e.energy_upper.substring(0,8))+keyval('Path and loop floor',e.curve_energy_lower.substring(0,8));
    $('netPairs').innerHTML=keyval('Entangled bonds, at least',pc(e.mean_entangled_edge_fraction_lower,2));
    $('netNote').textContent=ok?'At least one junction must occur in every explanation. This is an example of a required shape. The site and orientation are unknown.':'The bound permits a description by paths and loops. The experiment could still contain junctions.';
    scene('net',w=>{
      const cols=2*Math.floor((w-35)/60)+1, step=Math.min((w-12)/(cols-1),32);
      const xy=(x,y)=>[w/2+step*x,76+32*y];
      let z='';
      for(let i=-(cols-1)/2;i<=(cols-1)/2;i++)for(let j=-2;j<=2;j++){
        const [x,y]=xy(i,j);
        if(i<(cols-1)/2)z+=line(x,y,x+step,y);
        if(j<2)z+=line(x,y,x,y+32);
        z+=dot(x,y,2.6,'#a6a6a6');
      }
      if(ok)for(const [a,b] of [[0,-1],[0,1],[-1,0]]){
        z+=line(...xy(0,0),...xy(a,b),'var(--data)',2.5)+dot(...xy(a,b),5)+dot(...xy(0,0),5);
      }
      return svg(w,152,z,ok?'Illustration of three neighbors in a common entangled factor.':'Square lattice with no certified junction.');
    });
  };
  $('planeChoice').onchange=e=>{pick.net=Number(e.target.value);update()};
  update();return update;
}

const peakPicks={
  kybse2:{temp:0,cost:3,direction:2},
  kcuf3:{temp:0,cost:4,direction:1}
};
const peakNames=['One axis','Two perpendicular axes','Three-axis average','Matched zones, nominal g','Matched zones, g range'];
const peakShort=['One axis','Two axes','Three axes','Nominal g','Range of g'];
const extentLabel=s=>s===9?'3a':s===7?'√7a':'Open';
function triangleGrid(width,sq){
  const w=Math.max(235,Math.floor(width)),dx=Math.min(33,(w-36)/8),dy=dx*Math.sqrt(.75),x0=w/2,y0=88;
  const at=(a,b)=>[x0+dx*(a-b/2),y0+dy*b];
  let z='';
  for(let b=-3;b<=3;b++)for(let a=-6;a<=6;a++){
    const p=at(a,b);
    if(p[0]<8||p[0]>w-8)continue;
    for(const [i,j] of [[1,0],[0,1],[1,1]]){
      const q=at(a+i,b+j);
      if(q[0]>8&&q[0]<w-8&&b+j<=3)z+=line(...p,...q);
    }
    z+=dot(...p,2.6,'#a7a7a7');
  }
  if(sq){
    const p=sq===9?at(-1,0):at(-1,1),q=sq===9?at(2,0):at(1,0);
    z+=line(...p,...q,'var(--data)',2.7)+dot(...p,5.2)+dot(...q,5.2);
    z+=text(x0,203,'Minimum span in one layer   '+extentLabel(sq),'middle','blue');
  }else z+=text(x0,203,'No diameter certified');
  return svg(w,213,z,'Triangular spin lattice. '+(sq?'The segment illustrates the span if the factor stays in one layer.':'No separation was established.'));
}

function cuGrid(width,count){
  const w=Math.max(245,Math.floor(width)),x0=w/2-67,y0=49;
  const at=(i,j,k)=>[x0+85*i+48*j,y0-31*j+81*k];
  let z='';
  for(let u=0;u<8;u++){
    const i=u&1,j=u>>1&1,k=u>>2&1,p=at(i,j,k);
    if(!i)z+=line(...p,...at(1,j,k),'#a9a9a9');
    if(!j)z+=line(...p,...at(i,1,k),'#a9a9a9');
    if(!k)z+=line(...p,...at(i,j,1),'#a9a9a9');
    z+=dot(...p,3.6,'#8e8e8e');
  }
  const a=at(0,0,1),b=at(count>=3?1:0,count>=5?1:0,0);
  if(count>=2)z+=line(...a,...b,'var(--data)',2.8)+dot(...a,5.3)+dot(...b,5.3);
  z+=text(x0+42,153,'4.126 Å');
  z+=text(x0-8,95,'3.914 Å','end');
  return svg(w,165,z,'Orthogonal copper grid with the implied geometric span highlighted.');
}

function peak(key){
  const tri=key==='kybse2',r=ref[key],p=peakPicks[key];
  const choices=r.rows.slice(0,7).map(e=>!e.error_multiple?'Central estimate only':
    e.error_multiple+' × reported error, '+Math.round(100*n(e.scale_lower))+'% scale');
  const material=tri?'KYbSe₂':'KCuF₃';
  const names=peakNames.slice(0,tri?5:3);
  const prompt=tri?'Can every entangled group fit inside a small triangular patch?':'How many sites have to belong to one group?';
  view.innerHTML=title(material,prompt,label('Reported signal · sensitivity','amber'))+`<div class="layout">
    ${panel('Spatial implication',`<dl class="metrics" id="peakNumbers" aria-live="polite"></dl>
      <figure id="peakGrid" class="art"></figure><p id="peakNote"></p>`,'','major')}
    ${panel('Interpret the signal',`${select('peakTemp','Reported Fisher density',r.settings.map(([t,a,e])=>t+' K   ·   '+a+' ± '+e),p.temp)}
      ${select('peakCost','Allowance for error and calibration',choices,p.cost)}
      ${select('peakAxes','Spin directions represented',names,p.direction)}
      <p class="small" id="peakCaution"></p>`)}
    ${panel('Which assumption matters?',`<div id="peakAlternatives" class="choices"></div>
      <p class="small">Rows show what follows for different calibrated observables. The measurement determines which row can be used.</p>
      <p id="peakLimits"></p>${note('directions','Directional bounds')}`)}
    ${panel('Experimental limits',`<p>${tri?'The reported window was ±0.025 reciprocal lattice units near a zone corner. The test requires the signal to come from inside that window. The authors used a 12 K background and normalized the base-temperature scattering to the spin sum.':'MAPS data were normalized to the full spin sum at 6 K. The elastic line and energies below 4 meV were masked. If magnetic intensity is missing, the resulting peak can be too high.'}</p>
      <p>We subtract the selected error, then multiply by the selected scale. This is an assumed total allowance, with no confidence level attached.</p>
      <div class="links">${source(ref.sources[key][0],tri?'Neutron study':'Corrected value')}${source(ref.sources[key][1],tri?'Published article':'Original reduction')}${note('evidence','Evidence')}</div>`)}
    </div>`;
  const update=()=>{
    const row=r.rows[7*p.temp+p.cost],e=row.bounds[p.direction];
    const k=e.depth_lower,sq=e.planar_diameter_squared_or_interlayer_lower;
    const span=k>=5?'7.03':k>=3?'5.69':k>=2?'3.91':dash;
    const a=tri?extentLabel(sq):span;
    exported={material,kind:r.kind,reported:r.settings[p.temp],temperature_K:row.temperature_K,
      error_multiple:row.error_multiple,scale_lower:row.scale_lower,observable:names[p.direction],...e,
      hypotheses:'True normalized Fisher lower bound, calibrated spin response and effective spin-half equilibrium. See docs/evidence.md.',
      spatial_reading:tri?'If confined to one layer, units of nearest-neighbor spacing. Otherwise a factor crosses layers.':'Diameter on the ideal copper grid, nominal angstroms.',
      ...(tri?{}:{nominal_diameter_angstrom:span}),sources:ref.sources[key]};
    $('peakNumbers').innerHTML=metric('Depth, at least',k===1?dash:k,k>1?'spins':'')+metric('Fisher floor',n(row.density_lower).toFixed(3))+
      metric(tri?'In-layer span':'Nominal span',a,tri?'':'Å');
    $('peakAxes').selectedIndex=p.direction;
    const phrase=k>1?'A factor of at least '+k+' spins is required. ':'The signal does not force an entangled group in this reading. ';
    $('peakNote').textContent=tri?phrase+(sq?'That factor must cross layers or span at least '+a+' in one layer. The dark line illustrates the distance. Each nearest-neighbor step has length a.':'The patch test cannot rule out confinement within a layer at this setting.'):
      phrase+(k>=5?'A unit box has four pairs of opposite corners. Any five sites must span at least its body diagonal or extend outside that box.':'The distance assumes the nominal copper grid. A single peak does not identify which sites share the factor.');
    $('peakCaution').textContent=[
      'One measured spin direction. Other directions can have arbitrary responses.',
      'Requires equal weighting of two orthogonal components. Unequal magnetic g factors need correction.',
      'Requires the full spin trace divided by three, or a justified reconstruction.',
      'Requires matched in-plane zones and g factors of 3.0 and 1.8. Folding peaks by symmetry alone is insufficient.',
      'Requires matched zones. The ratio of the two g factors varies from 3/8 to 6/7.'][p.direction];
    $('peakAlternatives').innerHTML=join(row.bounds.map((v,i)=>`<button type="button" aria-pressed="${p.direction===i}" data-axis="${i}"><span>${peakShort[i]}</span><span>${v.depth_lower===1?'Open':'≥ '+v.depth_lower+' spins'}</span><span>${tri?extentLabel(v.planar_diameter_squared_or_interlayer_lower):v.depth_lower>=5?'≥ 7.02 Å':v.depth_lower>=3?'≥ 5.68 Å':'Open'}</span></button>`));
    if(tri){
      const threshold=n(e.patch_caps['9']);
      $('peakLimits').textContent='To require 3a or an interlayer group, the calibrated floor must exceed '+(Math.ceil(threshold*100000)/100000).toFixed(5)+' for this response.'+(e.response==='star-box'&&Math.abs(n(row.density_lower)-threshold)<.002?' The margin here is under 0.002. Rounding alone could reverse it.':'');
    }else $('peakLimits').textContent='With a uniform average across chains, the intersection test would require '+e.intersection_if_dephased+' sites of one group on one chain. That average is unverified for this record.';
    scene('peakGrid',w=>tri?triangleGrid(w,sq):cuGrid(w,k));
  };
  for(const [id,s] of [['peakTemp','temp'],['peakCost','cost'],['peakAxes','direction']]){
    $(id).onchange=e=>{p[s]=Number(e.target.value);update()};
  }
  $('peakAlternatives').onclick=e=>{
    const b=e.target.closest('button');
    if(!b)return;
    p.direction=Number(b.dataset.axis);update();
    $('peakAlternatives').querySelector('[data-axis="'+p.direction+'"]').focus();
  };
  update();return update;
}

const testRoutes=['scans','shapes','interval','both-sides','revival','one-axis','phase-pair','test','fisher','plaquette','repeat','quartet','tags','nitrogen','blind','order','cycle','shots','entropy','heat'];
const testNav=()=>`<nav class="subtabs" aria-label="Measurement type">${join([['scans','Channel contrast'],['shapes','Spectral shapes'],['interval','Spin interval'],['both-sides','Both sides'],['revival','Loss and return'],['one-axis','One axis'],['phase-pair','Bond direction'],['test','Bond averages'],['fisher','Fisher density'],['plaquette','Four spins'],['repeat','Carbon pair'],['nitrogen','Nitrogen'],['quartet','Dimer pair'],['tags','Pulse tags'],['blind','Hidden sign'],['order','Pair order'],['cycle','Spin cycle'],['shots','Three batches'],['entropy','Spin entropy'],['heat','Heat window']].map(([id,name])=>`<a href="#${id}" ${route===id?'aria-current="page"':''}>${name}</a>`))}</nav>`;
const unit=1000000000n;
const filterUnit=10000000000n;
function decimal(raw) {
  if(!/^-?(?:\d+|\d*\.\d{1,9})$/.test(raw)||raw.length>15)return null;
  const parts=raw.replace('-','').split('.');
  return (raw.startsWith('-')?-1n:1n)*(BigInt(parts[0]||0)*unit+BigInt((parts[1]||'').padEnd(9,'0')));
}
function thermalFloor(energy,temperature){
  // Same 63-term lower Taylor sum and rational rounding as spectra.py.
  if(energy<0n||temperature<=0n)throw Error('Bad thermal inputs');
  let a=energy*1000000n,b=86174n*temperature;
  if(a>32n*b){a=32n;b=1n}
  let x=1n,y=1n;
  for(let i=63n;i>=1n;i--){
    y=y*b*i;x=y+a*x;
  }
  return filterUnit*(x-y)**2n/((x+y)**2n);
}
function fmt(num,den,d=5,upper=false){
  // Exact truncation outwards on positive bounds.
  if(den<=0n)return 'Unbounded';
  if(num<0n)return '−'+fmt(-num,den,d,!upper);
  const k=10n**BigInt(d),v=(num*k+(upper?den-1n:0n))/den;
  return (v/k).toString()+(d?'.'+(v%k).toString().padStart(d,'0'):'');
}
const inputBox=(id,name,val)=>`<label class="field" for="${id}">${name}<input id="${id}" inputmode="decimal" type="text" maxlength="15" value="${val}"></label>`;
function scans(){
  const fields=['oddLo','evenHi','cap','eFloor','tUpper','period'];
  const defaults=[['362','119','20','0.25','1.5','1'],['280','220','9','0.48','0.30','6']];
  view.innerHTML=title('Test a measurement','Can the two channels come from independent spin groups?',label('Relative intensity'))+testNav()+`<div class="layout">
   ${panel('Matched measurements',`${select('scanMode','Target',['Opposite legs','Sites at a selected spacing'],0)}
     <div class="inputs">${inputBox('oddLo','Odd lower limit','362')}${inputBox('evenHi','Even upper limit','119')}
     ${inputBox('cap','Extra even weight (%)','20')}${inputBox('eFloor','True energy floor (meV)','0.25')}
     ${inputBox('tUpper','Temperature ceiling (K)','1.5')}<div id="periodWrap" hidden>${inputBox('period','Spacing in lattice steps','1')}</div></div>
     <p class="small">Use corrected, symmetrized intensities in the same units. Include all statistical and systematic errors. An empty tail allowance means the even signal has no proven cap.</p>
     <div class="links"><button id="example">Load example</button><button id="clear">Clear</button></div>`)}
   ${panel('What follows',`<div id="output" aria-live="polite"></div><p class="small" id="exampleFlag"></p>
     <div class="links"><button id="asInput">Download CLI input</button></div>`)}
   ${panel('What to measure',`<p id="recipe"></p><p>The energy floor applies to the true odd transitions, including resolution tails. Even weight below the detector cutoff, above its energy range and in the elastic line needs an upper bound. Enter the maximum extra as a percentage of the seen even weight.</p>
     <div class="links"><a class="external" href="#shapes">Independent gains</a>${note('experiments','DIMPY experiment')}${note('interference','Interference')}${note('grids','Momentum grids')}</div>`)}
   ${panel('Assumptions',`<p>Equilibrium on the observed spins, matched momentum kernels, the same spin components and a common gain. Use conservative limits after separating the channels. The command-line version also treats coherent mixing, detector errors and count statistics.</p>
     <p>Each decision compares exact rational numbers. A margin displayed close to zero may require more digits to resolve.</p>${note('spectroscopy','Spectral convention')}`)}
  </div>`;
  let sample=true,cliInput=null;
  const output=$('output'),asInput=$('asInput');
  function update(){
    save.disabled=asInput.disabled=true;
    exported=cliInput=null;
    const grid=$('scanMode').value==='1';
    $('periodWrap').hidden=!grid;
    $('recipe').textContent=grid?'Use two alternating momentum grids with m points each. In units of π take 2j/m and (2j+1)/m for j from 0 to m−1. Match their widths, shifts and weights before averaging the signals.':'Use the difference and sum of the two leg spin operators. Measure near the same momentum along the legs. Bound channel leakage and their interference together. The sum and difference can interfere even when the geometric leakage looks small.';
    $('exampleFlag').textContent=sample?'Design example only. These limits are illustrative.':'Conditional on the entered limits and physical assumptions.';
    const vals=fields.map(id=>$(id).value.trim());
    const [odd,even,cap,e,t,m]=vals.map(decimal);
    const fail=message=>{output.innerHTML=`<h3 class="decision">Unresolved</h3><p>${message}</p>`};
    if(!vals[2])return fail('The missing even intensity has no upper bound. A positive decision would be unsafe.');
    if([odd,even,cap,e,t].some(v=>v===null||v<0n)||t===0n||
       (grid&&(m===null||m<=0n||m%unit||m>1000000n*unit)))
       return fail('Use nonnegative decimals with up to nine places and a positive temperature. The grid spacing must be a whole number from 1 to 1,000,000.');
    const period=grid?Number(m/unit):1;
    const f=thermalFloor(e,t);
    const score=odd*f*100n*unit-even*(100n*unit+cap)*filterUnit;
    const ok=score>0n;
    const ratio=fmt((100n*unit+cap)*filterUnit,100n*unit*f,5,true);
    const margin=fmt(score,100n*unit*filterUnit*unit,7);
    const result=!ok?'This test leaves the target explanation open.':
      grid?'Some factor must include sites separated by an odd multiple of '+period+' lattice steps. The exact multiple is unknown.':
      'Every mixture of states confined to individual legs is excluded. Each leg can have arbitrary entanglement within it.';
    output.innerHTML=`<h3 class="decision">${ok?(grid?'Span of at least '+period+' steps':'Independent legs excluded'):'Unresolved'}</h3>
      <p>${result}</p><dl class="facts">${keyval('Thermal factor, at least',fmt(f,filterUnit,10))}
      ${keyval('Sufficient ratio, exceed',ratio)}${keyval('Margin, at least',margin)}
      ${grid?keyval('Momentum settings',period*2):''}</dl>`;
    const data={schema:grid?'qr-comb/1':'qr-parity/1',kind:sample?'design':'measurement',
      source:sample?'Illustrative design from the offline atlas.':'User-entered atlas intervals. Supply sample identity and evidence before scientific use.',
      state:'spin-gibbs',channel_units:'common-symmetrized',
      ...(grid?{period,coordinate:'integer lattice steps'}:{}),
      min_abs_E_meV:vals[3],temperature_upper_K:vals[4],even_tail_ratio_cap:String(cap)+'/'+String(100n*unit),
      observations:[{id:'odd',bounds:[vals[0],null],response:{odd:[1,1],even:[0,0]}},
                    {id:'even',bounds:[0,vals[1]],response:{odd:[0,0],even:[1,1]}}]};
    // The one-sided endpoints are the worst corner for the contrast. The
    // proof needs no upper odd value and no lower even value.
    cliInput=data;
    exported={kind:sample?'illustration':'user input',excluded:ok,result,lower_margin:margin,
      sufficient_ratio_exceed:ratio,input:data};
    asInput.disabled=save.disabled=false;
  }
  function reset(){
    sample=true;
    fields.forEach((id,i)=>{$(id).value=defaults[Number($('scanMode').value)][i]});
    update()
  }
  for(const id of fields)$(id).oninput=()=>{sample=false;update()};
  $('scanMode').onchange=reset;
  $('example').onclick=reset;
  $('clear').onclick=()=>{sample=false;fields.forEach(id=>$(id).value='');update();$('oddLo').focus()};
  asInput.onclick=()=>{if(cliInput)download(cliInput,'quantum-ruler-intervals.json')};
  update();return update;
}


// Thermal boundaries are interval certificates in ref.yb. Floating point
// is used only to draw the picture, never to decide the displayed state.
const ybPaper=()=>source(agentRoot+'/blob/v'+version+'/docs/revival.pdf','Preprint');
const rySize=id=>Math.max(248,Math.floor($(id).getBoundingClientRect().width));
const ryFigure=(id,w,h,t,alt)=>{$(id).innerHTML=svg(w,h,t,alt)};
function ybView(){
  const cases=ref.yb.sweeps;
  view.innerHTML=title('Yb₂Be₂SiO₇','Which orientation loses pair entanglement as the field rises?',tagModel)+`<div class="layout">
    ${panel('Two orthogonal bonds',`<dl class="metrics compact" aria-live="polite" id="ybRead"></dl>
      <figure class="art" id="ybWindows"></figure>
      <p class="decision" id="ybVerdict"></p><div id="ybRanges"></div>
      <p class="small">Bars show separable intervals. The vertical line marks the selected field. Values in the table are rounded. The decision uses the complete root brackets.</p>
      <div class="links"><a href="#revival">Count the same bonds</a><a href="#phase-pair">Resolve the orientation</a>${ybPaper()}</div>`,'','major')}
    ${panel('Field along [110]',`${select('ybTemp','Temperature (K)',cases.map(x=>x.temperature_K),4)}
      <label class="range-label" for="ybField">Field intensity <output id="ybNow"></output></label>
      <input id="ybField" type="range" min="0" max="8000" step="1" value="3600">
      <div class="links"><button id="ybWarm">1.2 K at 3.6 T</button><button id="ybCold">0.4 K at 2.13 T</button></div>
      <dl id="ybFacts" class="facts"></dl>
      <p class="small">Both isolated-dimer fits use the same zero-field levels. The sign of a polarized neutron contrast could tell the orientations apart.</p>
      <div class="links">${source(ref.yb.inputs.source,'Experiment')}${note('revival','Assumptions')}</div>`,'','settings')}
    ${panel('An interval shared by both fits',`<p>Between 1.19 and 1.21 K, both fits predict one separable orientation and one entangled orientation from <strong>3.25 to 4 T</strong>. This count survives independent exchange shifts up to 0.005 meV and in-plane g values from 1.635 to 1.715.</p>
      <p>At 0.4 K the nominal intervals are much narrower. The crossing near 1.5 T does not locate the loss of pair entanglement.</p>
      <p class="small">These are predictions for specified Hamiltonians. Additional interactions and off-diagonal magnetic response may matter in the crystal.</p>`)}
    ${panel('Try forgetting the bond label',`<p>At zero field the two orientations have the same amount of pair entanglement. With their labels erased, an equal mixture of the two density matrices is separable at every temperature.</p><p class="small">A powder average has its own weights. It need not implement this equal mixture.</p><div class="links"><a href="#one-axis">Test a partial measurement</a></div>`)}
    </div>`;
  let temp=4,field=3600;
  function compare(edge){
    if(!edge)return 'entangled';
    const scale=x=>BigInt(x.replace('.','')),h=BigInt(field)*10000000n;
    if(h<scale(edge.enter_T[0])||h>scale(edge.leave_T[1]))return 'entangled';
    if(h>=scale(edge.enter_T[1])&&h<=scale(edge.leave_T[0]))return 'separable';
    return 'unresolved';
  }
  function draw(){
    const row=cases[temp],rows=[],hits=[],w=rySize('ybWindows'),x=t=>55+t*(w-68)/8;
    const strength=(field/1000).toFixed(3);
    $('ybNow').textContent=strength+' T';
    let marks='';
    for(let i=0;i<=8;i+=w>=400?1:2){
      marks+=line(x(i),10,x(i),157)+text(x(i),175,i);
    }
    marks+=text((55+w-13)/2,196,'Field (T)');
    row.fits.forEach((fit,j)=>{
      const hit=[];
      for(const [k,sub] of ['A','B'].entries()){
        const edge=fit[sub],y=26+j*82+k*34;
        const state=compare(edge);
        if(state==='separable')hit.push(sub);
        const span=edge?n(edge.enter_T[0]).toFixed(4)+'–'+n(edge.leave_T[1]).toFixed(4):'None';
        rows.push([fit.model+' · '+sub,span,state==='separable'?'<strong>Separable</strong>':state==='entangled'?'Entangled':'Unresolved']);
        marks+=text(1,y+4,'Fit '+fit.model+' '+sub,'start')+line(x(0),y,x(8),y,'#bcbcbc',1);
        if(edge)marks+=`<rect x="${x(n(edge.enter_T[0]))}" y="${y-7}" width="${Math.max(.65,x(n(edge.leave_T[1]))-x(n(edge.enter_T[0])))}" height="14" fill="#222"/>`;
      }
      hits.push(hit.join(' + ')||'None');
    });
    marks+=line(x(field/1000),4,x(field/1000),157,'#fff',3)+line(x(field/1000),4,x(field/1000),157,'#111',1);
    ryFigure('ybWindows',w,202,marks,'Field intervals of separable pairs at '+row.temperature_K+' K. Exact values are listed below.');
    $('ybRead').innerHTML=metric('Field',strength,'T')+metric('Fit 1 separable',hits[0])+metric('Fit 2 separable',hits[1]);
    $('ybRanges').innerHTML=table(['Bond','Separable (T)','Here'],rows);
    $('ybVerdict').textContent=hits[0]==='A'&&hits[1]==='B'?'Each fit leaves one orientation entangled. They disagree on which one.':hits[0]!==hits[1]?'At this field, the two fits predict different sets of separable bonds.':hits[0]==='None'?'Both fits predict entanglement on both orientations.':'The two fits give the same count and assignment.';
    $('ybFacts').innerHTML=keyval('Zero-field concurrence',n(row.zero_field_concurrence[0]).toFixed(4))+keyval('With labels erased','0 at zero field')+keyval('Common threshold','1.386 K at zero field');
    exported={kind:ref.yb.kind,temperature_K:row.temperature_K,field_T:strength,field_direction:'[110]',assumptions:ref.yb.inputs,
      predictions:row.fits.map(f=>({model:f.model,A:compare(f.A),B:compare(f.B),boundaries:f}))};
  }
  const set=(t,f)=>{temp=t;field=f;$('ybTemp').selectedIndex=t;$('ybField').value=String(f);draw()};
  $('ybWarm').onclick=()=>set(4,3600);$('ybCold').onclick=()=>set(1,2130);
  return binder(draw,{ybTemp:x=>temp=Number(x),ybField:x=>field=Number(x)});
}

function phaseView(){
  const settings=['ryZeroLo','ryZeroHi','ryPiLo','ryPiHi','ryGainLo','ryGainHi','ryErrLo','ryErrHi'];
  const names=['First reading, low','First reading, high','Second, low','Second, high','Relative gain, low','Relative gain, high','Residual, low','Residual, high'];
  const presets=[['2.71','2.92','.23','.44','.9','1.1','-1','1'],['2.50','2.71','5.18','5.39','.9','1.1','-1','1']];
  view.innerHTML=title('Resolve a bond orientation','Use the sign of a difference at two momenta with the same magnitude.',label('Polarized neutron test'))+testNav()+`<div class="layout">
    ${panel('The x bond in Yb₂Be₂SiO₇',`<dl class="metrics compact" id="ryRead" aria-live="polite"></dl><figure class="art" id="ryPhases"></figure>
     <p id="ryConclusion" class="decision"></p>
     <p>Measure the full equal-time y component at 0.4 K in zero field. Start with <strong>Q along z</strong>. Turn to <strong>Q along x</strong> at the same length, approximately 0.970 Å⁻¹. Check the low-temperature dimer spacing first.</p>
     <p class="small">The x-bond term changes sign. The y-bond term keeps its phase. Correct for form factor and polarization. Cover all residuals, including other displacements, missed energy and elastic intensity, before assigning the sign.</p>
     <div class="links"><a href="#yb">Compare the fits</a>${note('revival','Geometry')}${ybPaper()}</div>`,'','major')}
    ${panel('Calibrated intervals',`<p id="ryKind" class="small"></p><div class="inputs">${join(settings.map((id,i)=>inputBox(id,names[i],presets[0][i])))}</div>
      <p class="small">First reading minus gain times second reading minus signed residual. A common positive scale can be unknown.</p>
      <div class="links"><button id="ryFitA">Fit 1 trial</button><button id="ryFitB">Fit 2 trial</button><button id="ryInput">Save input</button></div>`,'','settings')}
    ${panel('What a sign can settle',`${table(['Fit','Q along z','Q along x','Difference'],ref.yb.phase.predictions.map(row=>[row.model,...[row.Qz,row.Qx,row.contrast].map(x=>n(x[0]).toFixed(3))]))}
     <p>These simulated intensities assume A lies along x, equal populations and the printed diagonal magnetic tensors. Other interactions can change the prediction. A sign alone cannot establish entanglement.</p>`)}
    </div>`;
  let sample=0;
  function draw(){
    const labels=settings.map(id=>$(id).value.trim()),v=labels.map(decimal);
    $('ryKind').textContent=sample<0?'Entered values at the stated settings.':'Simulated trial around fit '+(sample+1)+'.';
    const fail=v.some(x=>x===null)||v.some((x,i)=>i%2===0&&x>v[i+1])||v[0]<0n||v[2]<0n||v[4]<=0n;
    save.disabled=$('ryInput').disabled=fail;
    if(fail){
      exported=null;$('ryRead').innerHTML='';$('ryPhases').innerHTML='';
      $('ryConclusion').textContent='Check the interval endpoints. Intensities must be nonnegative and the gain positive. Use up to nine decimal places.';return;
    }
    const [a,b,c,d,e,f,g,h]=v,low=(a-h)*unit-d*f,high=(b-g)*unit-c*e,scale=unit*unit;
    const sign=low>0n?'positive':high<0n?'negative':'unresolved';
    const w=rySize('ryPhases'),l=Number(low)/1e18,r=Number(high)/1e18,s=Math.max(.05,Math.abs(l),Math.abs(r))*1.08,x=t=>w/2+t*(w/2-14)/s;
    const z=line(11,46,w-11,46)+line(w/2,18,w/2,69,'#777')+line(x(l),46,x(r),46,'#111',6)+dot(x(l),46,4)+dot(x(r),46,4)+
      text(w/2,12,'Zero')+text(8,85,'Negative · fit 2','start')+text(w-8,85,'Positive · fit 1','end');
    ryFigure('ryPhases',w,92,z,'Corrected signed difference relative to zero');
    $('ryRead').innerHTML=metric('Sign',sign)+metric('Lower limit',fmt(low,scale,3))+metric('Upper limit',fmt(high,scale,3,true));
    $('ryConclusion').textContent=sign==='positive'?'Positive throughout. Among the two assignments, fit 1 has this sign.':sign==='negative'?'Negative throughout. Among the two assignments, fit 2 has this sign.':'The interval reaches zero. These inputs leave the sign open.';
    exported={sign,low:fmt(low,scale,18),high:fmt(high,scale,18,true),input:{schema:'qr-phase-pair/1',kind:sample<0?'summary':'design',
      source:sample<0?'User-entered bounds in Quantum Ruler':ref.yb.inputs.source+' (simulated fit '+(sample+1)+')',
      component:'y along [-110]',displacement:'x bond along [110]',temperature_K:'0.4',field_T:'0',
      assumptions:'Full equal-time responses at equal modulus with positive x-bond coefficient. Signed residual includes all other differences.',
      in_phase:labels.slice(0,2),opposite_phase:labels.slice(2,4),relative_gain:labels.slice(4,6),difference_nuisance:labels.slice(6)}};
  }
  function choose(i){sample=i;settings.forEach((id,j)=>$(id).value=presets[i][j]);draw()}
  settings.forEach(id=>$(id).oninput=()=>{sample=-1;draw()});
  $('ryFitA').onclick=()=>choose(0);$('ryFitB').onclick=()=>choose(1);
  $('ryInput').onclick=()=>{if(exported)download(exported.input,'phase-pair.json')};
  draw();return draw;
}

function axisView(){
  const cells=['avX','avY','avZ','avB','avCX','avCY','avCZ','avM','avN'];
  const presets=[['0','0','.5','.5','0','0','.4','.05','.01'],['0','0','.5','.5','0','0','.36','.05','0']];
  view.innerHTML=title('One measured spin direction','Can any unseen coherence still entangle this pair?',label('Exact conditional means'))+testNav()+`<div class="layout">
    ${panel('Worst allowed pair',`<dl class="metrics compact" aria-live="polite" id="avRead"></dl><figure class="art" id="avLine"></figure>
      <p id="avResult" class="decision"></p>
      <p>Measure one Pauli direction on the first spin. On the second, obtain all three means and their products with that first reading. The missing coherences are allowed to take any physical values.</p>
      <p class="small">Negativity runs from zero for every separable pair to one half for a Bell pair. A positive maximum leaves both possibilities open. The Python verifier also constructs an entangled example when the cap fails.</p>
      <div class="links">${note('revival','Completion proof')}${ybPaper()}<a href="#revival">Track a field change</a></div>`,'','major')}
    ${panel('Pauli measurements',`<p class="small" id="avCaption"></p>
      ${inputBox('avB','First spin, measured mean',presets[0][3])}
      <div class="inputs">${join(['X','Y','Z'].map((label,i)=>inputBox(cells[i],'Second spin '+label,presets[0][i])+inputBox(cells[i+4],'Product with '+label,presets[0][i+4])))}</div>
      <div class="inputs">${inputBox('avM','Eigenvalue floor',presets[0][7])}${inputBox('avN','Negativity cap',presets[0][8])}</div>
      <div class="links"><button id="avExample">Open case</button><button id="avSafe">Separable case</button><button id="avInput">Save input</button></div>`,'','settings')}
    ${panel('Where the floor comes from',`<p>This is a lower bound on the smallest eigenvalue of the complete pair before either measurement. Use zero if unknown. A full-rank spatial average need not imply full-rank individual pairs.</p><p class="small">The controls take point values. For noisy data, certify the worst case over the entire error region. A rounded fit alone cannot rule out all entangled states.</p>`)}
    </div>`;
  let demo=0;
  function draw(){
    const raw=cells.map(id=>$(id).value.trim()),v=raw.map(decimal);
    const s=10n**12n;
    $('avCaption').textContent=demo<0?'Entered point values.':'Simulated two-spin control.';
    const invalid=msg=>{
      $('avResult').textContent=msg;$('avRead').innerHTML='';$('avLine').innerHTML='';
      save.disabled=$('avInput').disabled=true;exported=null;
    };
    if(v.includes(null))return invalid('Enter decimals with at most nine digits after the point.');
    const [ax,ay,az,b,cx,cy,cz,m,n0]=v.map(x=>x*1000n),a=[ax,ay,az],c=[cx,cy,cz];
    if(m<0n||4n*m>s||n0<0n||2n*n0>s)return invalid('Choose a floor between 0 and 0.25 and a cap between 0 and 0.5.');
    const square=vec=>vec.reduce((sum,x)=>sum+x*x,0n);
    for(const j of [-1n,1n]){
      const w=s+j*b-4n*m;
      if(w<0n||square(a.map((x,i)=>x+j*c[i]))>w*w)return invalid('These measurements and the stated floor cannot hold for any physical pair.');
    }
    function holds(y){
      const d=s-2n*m+2n*y;
      return square(c.map((x,i)=>x*d-a[i]*b))<=(2n*d*(m+y))**2n;
    }
    const certain=holds(0n),yes=holds(n0);
    let lo=0n,hi=certain?0n:s/2n;
    while(hi-lo>1n){const k=(hi+lo)/2n;if(holds(k))hi=k;else lo=k}
    const w=rySize('avLine'),x=t=>17+(w-34)*2*Number(t)/1e12;
    let art=line(17,51,w-17,51,'#bbb',2)+line(17,51,x(hi),51,'#151515',7)+dot(x(hi),51,5);
    for(let i=0;i<=5;i++)art+=text(x(BigInt(i)*s/10n),77,(i/10).toFixed(1));
    const tx=Math.max(40,Math.min(w-40,x(n0)));
    art+=line(x(n0),23,x(n0),63,'#111',1)+text(tx,13,'Test cap');
    ryFigure('avLine',w,83,art,'Possible negativity from zero to the worst allowed value');
    $('avRead').innerHTML=metric('Maximum, upper limit',fmt(hi,s,6,true))+metric('Cap holds',yes?'Yes':'No')+metric('All separable',certain?'Yes':'Open');
    $('avResult').textContent=certain?'Every compatible pair is separable.':yes?'All completions respect this cap. An entangled completion is still possible.':'An entangled pair can exceed the cap. A separable pair fits the same readings.';
    exported={maximum_negativity:[fmt(lo,s,12),fmt(hi,s,12)],cap_holds:yes,all_original_pairs_separable:certain,input:{
      schema:'qr-axis/1',kind:demo<0?'summary':'simulation',source:demo<0?'User-entered values in Quantum Ruler':'Two-spin control in Quantum Ruler',
      assumptions:'Point values and an independently justified lower eigenvalue bound on the joint state.',
      measured:raw[3],remote:raw.slice(0,3),correlations:raw.slice(4,7),eigenvalue_floor:raw[7],negativity_cap:raw[8]}};
    $('avInput').disabled=save.disabled=false;
  }
  const fill=i=>{demo=i;cells.forEach((id,j)=>$(id).value=presets[i][j]);draw()};
  for(const id of cells)$(id).oninput=()=>{demo=-1;draw()};
  $('avExample').onclick=()=>fill(0);$('avSafe').onclick=()=>fill(1);
  $('avInput').onclick=()=>{if(exported)download(exported.input,'axis.json')};
  draw();return draw;
}

const ryGrid=10n**24n;
function ryDecimal(raw){
  if(!/^-?(?:\d+|\d*\.\d{1,10})$/.test(raw)||raw.length>15)return null;
  const [m,f='']=raw.replace('-','').split('.');
  return (raw[0]==='-'?-1n:1n)*(BigInt(m||0)*ryGrid+BigInt(f.padEnd(24,'0')));
}
function ryWeight(caps,r,odd,strict){
  const s=ryGrid;
  if(caps.some(v=>v<0n||v>s||(strict&&!v))||caps.reduce((a,b)=>a+b)<s||2n*r>s||-2n*r>s)return null;
  let [a,b,c,d]=(odd?[1,2,0,3]:[0,3,1,2]).map(i=>caps[i]);
  if(a<b)[a,b]=[b,a];
  const t=a+b>s?s:a+b,small=2n*b<t?2n*b:t;
  if(r>=0n&&(4n*r*r>small*(2n*t-small)||(strict&&4n*r*r===small*(2n*t-small))))return null;
  const ceilRoot=x=>{const l=integerRoot(x);return l*l===x?l:l+1n};
  const k=ceilRoot(c*d),z=r-k;
  if(z<=0n)return [0n,1n];
  // Keep the two radical enclosures and the exact rational weight in
  // the same order as the Python verifier, including square radicands.
  const v=a*b+z*z-k*k,y=v*v-4n*a*b*z*z;
  if(y<0n)return null;
  const root=integerRoot(y);
  const upper=root*root===y?root:ceilRoot((y+s*s-1n)/(s*s))*s;
  const den=v+upper;
  let num=2n*a*z*z;
  if(num<z*den)num=z*den;
  return [num*num+z*z*den*den,num*den*s];
}
function revivalView(){
  const records=ref.yb.endpoints;
  const trials=[...new Set(records.map(x=>x.trial_error))];
  const ids=['rvA0','rvA1','rvA2','rvA3','rvAr','rvB0','rvB1','rvB2','rvB3','rvBr'];
  const names=['00 cap','01 cap','10 cap','11 cap'];
  const row=(start)=>`<div class="inputs">${join(names.map((x,i)=>inputBox(ids[i+(start?0:5)],x,'')))}</div>${inputBox(ids[start?4:9],start?'Real coherence 01 ↔ 10, lower':'Real coherence 00 ↔ 11, lower','')}`;
  view.innerHTML=title('Which pairs must lose and regain entanglement?','Match the same physical bonds across two field settings.',label('Two-endpoint test'))+testNav()+`<div class="layout">
    ${panel('Minimum overlap',`<dl class="metrics compact" id="rvRead" aria-live="polite"></dl>
      <figure class="art" id="rvDraw"></figure><p id="rvClaim" class="decision"></p><p id="rvEvidence" class="small"></p>
      <p>Enter upper bounds on four populations and a lower bound on one real coherence at each field. Both readings must use the same local bases and physical labels. Include drift between the sampling weights below.</p>
      <div class="links"><a href="#yb">Field map</a>${note('revival','Matching proof')}${ybPaper()}<button id="rvSave">Save input</button></div>`,'','major')}
    ${panel('Field sweep',`${select('rvSetup','Load a simulated design',['0.25 K · A in fit 1','0.25 K · B in fit 2','0.40 K · A in fit 1','0.40 K · B in fit 2'],0)}
       ${select('rvCost','Trial allowance per entry',trials.map(x=>Number(x).toString()),3)}
       ${inputBox('rvTV','Sampling distance, upper limit','0')}
       ${select('rvPath','Individual pair paths',['Continuous, real, full rank','Continuous and real','Continuous, symmetry unknown','Continuity unknown'],0)}
       <p class="small">Real means real in the fixed product frame. The first choice guarantees an interval for each qualifying bond. These intervals may occur at different fields.</p>`,'','settings')}
    ${panel('Lower field',`<div class="inputs">${inputBox('rvFirst','Field (T)','0')}${inputBox('rvTemp','Temperature (K)','.25')}</div>${row(true)}`)}
    ${panel('Higher field',`${inputBox('rvLast','Field (T)','2.9')}${row(false)}`)}
    </div>`;
  let setup=0,error=3,mode=0,trial=true;
  function example(){return records[setup*trials.length+error].input}
  function load(){
    const x=example();trial=true;
    [x.start,x.end].forEach((q,i)=>[...q.diagonal_caps,q.real_coherence_lower].forEach((v,k)=>$(ids[5*i+k]).value=v));
    $('rvFirst').value=x.field_T[0];$('rvLast').value=x.field_T[1];$('rvTemp').value=x.temperature_K;draw();
  }
  function draw(){
    const raw=[...ids,'rvFirst','rvLast','rvTemp','rvTV'].map(id=>$(id).value.trim());
    const v=raw.map(ryDecimal);
    const fail=msg=>{exported=null;save.disabled=$('rvSave').disabled=true;
      $('rvDraw').innerHTML='';$('rvRead').innerHTML='';$('rvEvidence').textContent='';$('rvClaim').textContent=msg};
    if(v.includes(null))return fail('Enter decimals with up to ten digits after the point.');
    if(v[10]>=v[11]||v[12]<0n||v[13]<0n||v[13]>ryGrid)return fail('Check the order of the fields, the temperature and the sampling distance from 0 to 1.');
    const a=ryWeight(v.slice(0,4),v[4],true,mode===0),b=ryWeight(v.slice(5,9),v[9],false,mode===0);
    if(!a||!b)return fail('These caps and the requested coherence cannot hold together. If a population vanishes, check the full-rank assumption.');
    const den=a[1]*b[1]*ryGrid,top=(a[0]*b[1]+a[1]*b[0])*ryGrid-(ryGrid+v[13])*a[1]*b[1],f=top>0n?top:0n;
    const confirmed=mode<=1?f:0n;
    const pcw=(p,q)=>fmt(p*100n,q,2)+'%',frac=pcw(confirmed,den);
    $('rvRead').innerHTML=metric('Loss and return',frac)+metric('Low field',pcw(...a))+metric('High field',pcw(...b));
    const w=rySize('rvDraw'),rw=w-14;
    let art='';
    for(const [idx,name,p,q] of [[0,'Entangled with positive YY',...a],[1,'Entangled with negative YY',...b],[2,'Same labels, opposite signs',f,den]]){
      const y=idx*50;
      art+=text(6,y+13,name,'start')+text(w-6,y+13,pcw(p,q),'end')+line(7,y+31,w-7,y+31,'#e6e6e6',10)+
        line(7,y+31,7+rw*Number(p*100000n/q)/100000,y+31,idx===2?'#101010':'#727272',10);
    }
    ryFigure('rvDraw',w,148,art,'Lower bounds on the fractions and their forced overlap');
    $('rvClaim').textContent=!f?'The two lower bounds need not select any of the same labels.':mode===0?'Each matched pair must be separable for a nonzero interval between the two fields.':mode===1?'Each matched pair must become separable at least once. The duration is open.':mode===2?'The YY signal must pass through zero on matched bonds. Complex coherences could preserve entanglement.':'Opposite endpoint signs are forced on the matched fraction. A jump can skip the intervening states.';
    $('rvEvidence').textContent=(trial?'Simulated readings for the selected Yb₂Be₂SiO₇ orientation. ':'User-supplied pointwise limits. ')+(mode<2?'The path conditions apply separately to every physical pair.':'No individual loss or return follows from these assumptions.');
    const at=j=>({diagonal_caps:raw.slice(j,j+4),real_coherence_lower:raw[j+4]});
    const x=example(),data={...x,kind:trial?'design':'summary',source:trial?x.source:'Entered endpoint bounds in Quantum Ruler',
      assumptions:trial?x.assumptions:'Simultaneous limits on all reported means. Field and symmetry assumptions apply to each physical pair.',
      sample:trial?x.sample:'Same physical label space, sampling variation bounded',basis:trial?x.basis:'Common fixed product frame at both fields and throughout',
      field_T:raw.slice(10,12),temperature_K:raw[12],sampling_tv_upper:raw[13],start:at(0),end:at(5),
      path:{...x.path,regularity:['continuous-full-rank','continuous','continuous','unspecified'][mode],
        cross_norm_upper:mode<2?'0':'1',measured_y_abs_upper:mode<2?'0':'1'}};
    exported={input:data,early:fmt(...a,12),late:fmt(...b,12),matched:fmt(f,den,12),loss_and_return:fmt(confirmed,den,12)};
    $('rvSave').disabled=save.disabled=false;
  }
  for(const id of [...ids,'rvFirst','rvLast','rvTemp'])$(id).oninput=()=>{trial=false;draw()};
  $('rvPath').onchange=e=>{mode=Number(e.target.value);draw()};$('rvTV').oninput=draw;
  $('rvSetup').onchange=e=>{setup=Number(e.target.value);load()};
  $('rvCost').onchange=e=>{error=Number(e.target.value);load()};
  $('rvSave').onclick=()=>{if(exported)download(exported.input,'revival.json')};
  load();return draw;
}

function cutView(){
  const cells=['csOdd','csEven','csTail','csT','csE','csSum'];
  const defaults=['880','172','0.05','0.30','0.48','500'];
  let demo=true,p=3,pos=0;
  const family=ref.cut.family;
  view.innerHTML=title('Both sides of a cut','How many spins must the same group contain on each side?',label('Matched channels'))+testNav()+`<div class="layout">
    ${panel('One common group',`<dl class="metrics" id="csNumbers" aria-live="polite"></dl>
      <p class="decision" id="csClaim"></p><dl id="csFacts" class="facts"></dl>
      <p id="csScope" class="small"></p>
      <div class="links">${note('cut','Spatial proof')}${source(agentRoot+'/blob/v'+version+'/docs/cut.pdf','Preprint')}<a href="#scans">Separate the channels</a></div>`,'','major')}
    ${panel('Calibrated bounds',`${select('csAxes','Matched spin components',['One axis','Two orthogonal axes','Three orthogonal axes'],2)}
      ${inputBox(cells[0],'Odd intensity, lower limit',defaults[0])}
      ${inputBox(cells[1],'Seen even intensity, upper limit',defaults[1])}
      ${inputBox(cells[2],'Unseen / seen even, upper limit',defaults[2])}
      ${inputBox(cells[3],'Temperature ceiling (K)',defaults[3])}
      ${inputBox(cells[4],'True odd energy floor (meV)',defaults[4])}
      ${inputBox(cells[5],'Full-period sum ceiling (optional)',defaults[5])}
      <div class="links"><button id="csExample">Load control</button><button id="csClear">Clear</button></div>`,'','settings')}
    ${panel('What three spins can miss',`<p>Two theoretical states give identical answers for every measurement on up to three spins. One can be prepared entirely from independent spins. A dynamical measurement forces a group crossing both sides in the other state.</p>
      ${select('csFamily','Spins on each side of the model',family.map(x=>String(x.sites_per_side)),0)}
      <figure id="csDiagram" class="art"></figure>
      <p id="csComparison" class="small"></p>`,label('Exact model'))}
    ${panel('How to set the scale',`<p>Use the same gain, spin components and normalized momentum weighting in both channels. Allow for interference and background before entering the limits.</p>
      <p>The optional sum is an upper bound on the average of both channels over a complete reciprocal period. It must cover missing signal, including the elastic line. With this field blank the test can only establish a crossing.</p>
      <div class="links"><a class="external" href="#shapes">Independent gains</a>${note('experiments','DIMPY experiment')}${note('interference','Coherent scattering')}</div>`)}
  </div>`;
  function model(){
    const row=family[pos],a=row.sites_per_side,b=row.each_side_lower;
    scene('csDiagram',width=>{
      const w=Math.max(252,width),left=29,right=w-10,total=right-left;
      const count=Math.min(14,a),gap=total/(count-1),ink='var(--text)';
      let art='';
      for(let j=0;j<2;j++){
        const y=25+68*j;
        art+=text(9,y+4,j?'B':'A')+line(left,y,right,y,ink);
        for(let i=0;i<count;i++){
          if(a>14&&i===7)continue;
          art+=dot(left+i*gap,y,3.6,ink);
        }
        if(a>14)art+=`<rect x="${left+6.42*gap}" y="${y-6}" width="${gap*1.16}" height="12" fill="#fff"/>`+
          text(left+7*gap,y+1,'…');
      }
      art+=text((left+right)/2,62,'At least '+b+' spins on each side');
      return svg(w,119,art,'Two sets with '+a+' spins each. At least '+b+' spins from each set must occur in a common group. Positions are unspecified.');
    });
    $('csComparison').textContent='For these '+(2*a)+' spins, all reductions through '+row.separable_marginals_through+' sites are fully separable. Four-site statistics taken across the system can still exclude separate sides. This family is independent of the entries above.';
  }
  function draw(){
    model();
    const raw=cells.map(k=>$(k).value.trim()),q=raw.map(decimal),relative=raw[5]==='';
    const [o,v,t,T,E,r]=q;
    $('csScope').textContent=demo?'Simulated 28-spin control. All triples agree with one fully separable preparation. No crystal has been assigned these intensities.':
      'Conditional on your intervals, the common gain and the spin-half thermal response. The positions of spins within a group are unspecified.';
    $('csFacts').innerHTML='';$('csNumbers').innerHTML='';
    exported=null;save.disabled=true;
    if(q.slice(0,relative?5:6).some(x=>x===null||x<0n)||!T||(!relative&&!r)){
      $('csClaim').textContent='Supply nonnegative values, a positive temperature and a positive period sum if used. Allow up to nine decimal places.';return;
    }
    const f=thermalFloor(E,T),num=2n*(f*o*unit-(unit+t)*v*filterUnit);
    const den=relative?unit*unit*filterUnit:r*unit*filterUnit;
    let b=0n;
    if(num>0n)b=relative?1n:p===3&&num<=2n*den?1n:(BigInt(p)*num+4n*den-1n)/(4n*den);
    if(b>1000000n){
      $('csClaim').textContent='Check the intensity units. Use the command line for results over a million spins per side.';return;
    }
    const selected={status:b?'excluded':'unresolved',each_side_lower:Number(b),total_in_same_factor_lower:Number(2n*b),
      normalized_positive_contrast_lower:b&&!relative?fmt(num,den,10):null};
    $('csNumbers').innerHTML=metric('Each side, at least',b?String(b):dash)+metric('In that group, at least',b?String(2n*b):dash,b?'spins':'');
    $('csClaim').textContent=!b?'The data leave separate sides possible in this test.':b===1n?
      'Every explanation confined to separate sides is excluded.':'Even unlimited entanglement on one side with only '+String(b-1n)+' spins from the other in each group is insufficient.';
    $('csFacts').innerHTML=keyval('Thermal weight, at least',fmt(f,filterUnit,6))+
       keyval('Positive contrast, at least',selected.normalized_positive_contrast_lower||dash)+
       keyval('Allowed missing even weight',fmt(t*100n,unit,2,true)+'% of seen');
    const spectrum={schema:'qr-parity/1',kind:demo?'simulation':'design',state:'spin-gibbs',channel_units:'common-symmetrized',
      source:demo?ref.cut.input.spectrum.source:'User-entered matched, separated channel bounds. Calibration and scattering assumptions need verification.',
      temperature_upper_K:raw[3],min_abs_E_meV:raw[4],even_tail_ratio_cap:raw[2],
      coherence_cap:0,coherence_justification:'Inputs must already bound each separated parity after all interference and background corrections.',
      observations:[{id:'odd',bounds:[raw[0],null],response:{odd:[1,1],even:[0,0]}},
                    {id:'even',bounds:[0,raw[1]],response:{odd:[0,0],even:[1,1]}}]};
    const calibration=relative?{mode:'relative',evidence:'One common unknown gain.'}:
      {mode:'period',full_period_sum_upper:raw[5],evidence:'Upper bound on normalized full-period sum including unobserved signal, in the same units.'};
    exported={input:{schema:'qr-cut/1',axes:p,sides:['A','B'],matched_kernel:demo?ref.cut.input.matched_kernel:
      'Identical normalized momentum average and spin response in both channels.',spectrum,calibration},selected,
      separate_illustration:family[pos]};
    save.disabled=false;
  }
  for(const k of cells)$(k).oninput=()=>{demo=false;draw()};
  $('csAxes').onchange=()=>{p=+$('csAxes').value+1;draw()};
  $('csFamily').onchange=()=>{pos=+$('csFamily').value;draw()};
  $('csExample').onclick=()=>{demo=true;cells.forEach((k,i)=>$(k).value=defaults[i]);draw()};
  $('csClear').onclick=()=>{demo=false;cells.forEach(k=>$(k).value='');draw()};
  draw();return draw;
}

function fisher(){
  const names=peakNames.slice(0,3);
  view.innerHTML=title('Test a measurement','How large must a spin group be to explain a neutron peak?',label('Fisher density'))+testNav()+`<div class="layout">
    ${panel('Calibrated input',`${inputBox('signal','Lower limit on normalized Fisher density','3.20')}
       ${select('axisCount','Component average',names,2)}
       <label class="check"><input id="patch" type="checkbox">Triangular lattice near the K point</label>
       <p class="small">Enable the diameter test only for the full, matched true momentum window specified in the proof, or a kernel supported inside it.</p>
       <div class="links"><button id="example">Load example</button><button id="clear">Clear</button></div>`)}
    ${panel('What follows',`<div id="output" aria-live="polite"></div><p class="small" id="exampleFlag"></p>`)}
    ${panel('Measurement convention',`<p>Use the Fisher information per spin for spin one-half. Add sine and cosine quadratures and average equally over the chosen orthogonal directions. Require a common spin response through the energy integral. A count rate without this calibration cannot be used.</p>
       <div class="links">${note('directions','Directional proof')}${note('evidence','Published peaks')}</div>`)}
    ${panel('Spatial meaning',`<p>Each product decomposition must place some weight on a group at least as large as the bound. The locations can vary. Depth alone does not prove entanglement between a particular pair. For the triangular test, a denotes the nearest-neighbor spacing.</p>`)}
  </div>`;
  let sample=true;
  function update(){
    save.disabled=true;exported=null;
    const raw=$('signal').value.trim(),x=decimal(raw),axes=Number($('axisCount').value)+1,tri=$('patch').checked;
    $('exampleFlag').textContent=sample?'Illustrative signal. Replace it with a calibrated lower limit.':'Conditional on your input and selected spin directions.';
    if(x===null||x<0n||x>1000000n*unit){
      $('output').innerHTML='<p>Enter a lower bound between zero and one million, with at most nine decimal places.</p>';return;
    }
    const excluded=k=>{
      if(axes===1)return x>k*unit;
      if(axes===2)return x*2n*k>unit*((k+2n)*k-k%2n);
      if(k===1n)return x*3n>unit*2n;
      if(k===3n)return x>2n*unit;
      return x*3n*k>unit*((k+4n)*k-2n*(k%2n))
    };
    let lo=0n,hi=3n*x/unit+1n;
    while(hi-lo>1n){
      const m=(hi+lo)/2n;
      if(excluded(m))lo=m;else hi=m;
    }
    const k=Number(hi),t=record.certificate.triangular,cap=s=>t[axes+':'+s];
    const span=tri?(x>decimal(cap(9))?9:x>decimal(cap(7))?7:0):0;
    let phrase=k===1?'No entanglement is certified.':'At least one quantum group must reach this size in every decomposition.';
    if(tri)phrase+=span?' The separate spatial test requires a group touching multiple layers or spanning at least '+extentLabel(span)+' in a single layer. The two groups can differ.':' The diameter test is inconclusive.';
    $('output').innerHTML=`<h3 class="decision">${k===1?'Unresolved':'Depth of at least '+k+' spins'}</h3>
      <p>${phrase}</p><dl class="facts">${keyval('Spin directions',axes)}
      ${tri?keyval('For √7a, exceed',cap(7))+keyval('For 3a, exceed',cap(9)):''}</dl>`;
    exported={kind:sample?'illustration':'user input',density_lower:raw,axes,depth_lower:k,
      triangular_K_window:!!tri,planar_diameter_squared_or_interlayer_lower:span};
    save.disabled=false;
  }
  $('signal').oninput=()=>{sample=false;update()};
  $('axisCount').onchange=$('patch').onchange=update;
  $('clear').onclick=()=>{sample=false;$('signal').value='';update();$('signal').focus()};
  $('example').onclick=()=>{sample=true;$('signal').value='3.20';update()};
  update();return update;
}

function plaquette(){
  const proof=record.local_four;
  const ids=['legUpper','rungUpper','magLower'],samples=['-0.119','-0.70','0'];
  view.innerHTML=title('Test a measurement','Do four adjacent spins remain entangled when the rest are discarded?',label('Four-spin test'))+testNav()+`<div class="layout">
   ${panel('Two neighboring rungs',`<p class="small">Use conservative, simultaneous limits on both legs and both rungs. Spin operators have eigenvalues ±1/2. The field direction defines the magnetization axis.</p>
      ${inputBox(ids[0],'Leg dot product, upper limit',samples[0])}
      ${inputBox(ids[1],'Rung dot product, upper limit',samples[1])}
      ${inputBox(ids[2],'Magnetization per rung, lower limit',samples[2])}
      <div class="links"><button id="example">Load example</button><button id="clear">Clear</button></div>`)}
   ${panel('Four-spin entanglement',`<div id="output" aria-live="polite"></div><p class="small" id="exampleFlag"></p>
      <figure class="art" id="fourSpins"></figure>${note('plaquettes','All seven bipartitions')}`)}
   ${panel('One observable',`<p>Weight the mean leg dot product by 3.54 and the mean rung dot product by 6.335. Subtract 4.75 times the polarization, which is one at full saturation. The same measurement neighborhood and weights must be used throughout.</p>
     <p>The coefficients define a test. No particular Hamiltonian, field or temperature is required to apply it.</p>`)}
   ${panel('What survives the trace',`<p>A biseparable state is a mixture of states each split into two independent groups. Each term can use a different split. A violation rules out every such construction.</p>
     <p>If an experiment averages over many pairs of rungs, the lower bound applies to the share of genuinely entangled plaquettes. With translation symmetry each plaquette has the same marginal.</p>`)}
   </div>`;
  let sample=true;
  function update(){
    const raw=ids.map(id=>$(id).value.trim());
    const [l,r,m]=raw.map(decimal);
    $('exampleFlag').textContent=sample?'Constructed input, based on a variational state.':'Conditional on simultaneous measurement limits.';
    save.disabled=true;exported=null;$('fourSpins').innerHTML='';
    if([l,r,m].some(v=>v===null)||l< -750000000n||r< -750000000n||l>250000000n||r>250000000n||m>unit||m< -unit){
      $('output').innerHTML='<p>Enter dot products between −0.75 and 0.25 and a polarization between −1 and 1, with at most nine decimal places.</p>';return;
    }
    const v=3540n*l+6335n*r-4750n*m;
    const b=decimal(proof.biseparable_lower)*1000n,g=decimal(proof.unrestricted_lower)*1000n;
    if(v<g||m>750000000n+r){
      $('output').innerHTML='<p>These limits violate a physical bound. Check the normalization before drawing a conclusion.</p>';return;
    }
    const ok=v<b,frac=ok?fmt(100n*(b-v),b-g,4):'0.0000';
    $('output').innerHTML=`<h3 class="decision">${ok?'All seven splits excluded':'Unresolved'}</h3>
      <p>${ok?'The genuine four-spin weight is at least '+frac+'%. This is a statement about the reduced state.':'These limits do not rule out a biseparable four-spin state.'}</p>
      <dl class="facts">${keyval('Observable ceiling',fmt(v,unit*1000n,9,true))}
      ${keyval('Biseparable floor',proof.biseparable_lower)}${keyval('Margin, at least',fmt(b-v,unit*1000n,9))}</dl>`;
    scene('fourSpins',w=>{
      const x=w/2-56,ink=ok?'var(--data)':'#969696';
      let d='';
      for(let y of [12,68]){
        d+=line(x,y,x+112,y,ink,1.8);
        for(let a of [x,x+112])d+=dot(a,y,6,ink);
      }
      for(let a of [x,x+112])d+=line(a,12,a,68,ink,1.8);
      return svg(w,86,d,'The four spins being tested, connected by two leg and two rung bonds.');
    });
    exported={kind:sample?'illustration':'user input',leg_dot_upper:raw[0],rung_dot_upper:raw[1],
      magnetization_per_rung_lower:raw[2],observable_upper:String(v)+'/1000000000000',excluded:ok,
      biseparable_lower:proof.biseparable_lower,unrestricted_lower:proof.unrestricted_lower,
      four_spin_weight_percent_lower:frac};
    save.disabled=false;
  }
  for(const id of ids)$(id).oninput=()=>{sample=false;update()};
  $('clear').onclick=()=>{sample=false;ids.forEach(id=>$(id).value='');update();$('legUpper').focus()};
  $('example').onclick=()=>{sample=true;ids.forEach((id,i)=>$(id).value=samples[i]);update()};
  update();return update;
}

function test(){
  view.innerHTML=title('Test a measurement','Enter a conservative upper limit on a measured spin correlation.',label('Static test'))+testNav()+`<div class="layout">
    ${panel('Calibrated input',`${select('testMode','Observable',['Dimer dot product','Ladder energy per spin','Square energy per spin'],0)}
      <label class="field" for="upper">Upper limit<input id="upper" type="number" step="any" value="-0.50" inputmode="decimal"></label>
      <p class="small" id="units"></p><div class="links"><button id="example">Load example</button><button id="clear">Clear</button></div>`)}
    ${panel('What follows',`<div id="output" aria-live="polite"></div><p class="small" id="exampleFlag"></p>`)}
    ${panel('How to set the limit',`<p>Use the largest value compatible with background, calibration, resolution, missing weights and noise together. For negative correlations this is the least negative allowed value. A central estimate alone is insufficient.</p><p>The calculation assumes spin one-half and the matching or lattice shown. For raw foreground and background counts with uncertain response use the command-line instrument.</p><div class="links">${note('spectroscopy','Input contract')}${note('experiments','Measurement plan')}</div>`)}
    ${panel('Run the full analysis',`<p>The source release includes worked examples, an exact linear program and a verifier that checks the reported inequalities without rerunning the search.</p><pre>python -m quantum_ruler analyze \\
  examples/contrast.json</pre>${source(agentRoot,'Get the instrument')}`)}
    </div>`;
  const modes=[
    ['-0.50','Mean spin dot product across a specified matching. Include all three components. Physical range −0.75 to +0.25.'],
    ['-0.48','Mean leg dot product plus 10/37 times the mean rung dot product, in the bulk limit. The coefficient defines the test, independently of the material Hamiltonian.'],
    ['-0.60','Sum of dot products on all distinct nearest-neighbor bonds divided by the number of sites. Use a square net with even periods of at least four.']
  ];
  let sample=true;
  function update(){
    const i=Number($('testMode').value), raw=$('upper').value.trim();
    $('units').textContent=modes[i][1];
    $('exampleFlag').textContent=sample?'Illustrative input. Replace it with your measured limit.':'The result depends on your input and the stated geometry.';
    save.disabled=true;exported=null;
    if(!/^-?(?:\d+|\d*\.\d{1,9})$/.test(raw)||raw.length>15){
      $('output').innerHTML='<p>Enter a decimal number with up to nine places.</p>';return
    }
    const neg=raw.startsWith('-'), parts=raw.replace('-','').split('.');
    const x=(neg?-1n:1n)*(BigInt(parts[0]||0)*1000000000n+BigInt((parts[1]||'').padEnd(9,'0')));
    const scalar=v=>BigInt(Math.round(n(v)*1e9)), table=record.certificate;
    const bottom=[-750000000n,scalar(table.geometry.bulk[0]),scalar(table.plane.bulk)][i];
    const threshold=[-250000000n,scalar(table.geometry.chain[0]),scalar(table.plane.curve)][i];
    if(x<bottom){$('output').innerHTML='<p>The limit is below the physical floor. Check units, calibration and the stated geometry.</p>';return}
    const margin=threshold-x, positive=margin>0;
    let result;
    if(!positive)result='This limit does not exclude the proposed explanation. It is compatible with a stronger signal hidden by uncertainty.';
    else if(i===0)result='At least '+(Number(margin*20000n/1000000000n)/100).toFixed(2)+'% of pair states must be entangled.';
    else if(i===1)result='At least '+(Number(margin*10000n/(threshold-bottom))/100).toFixed(2)+'% of rung partners must share a factor with one another on average. Independent chains are excluded.';
    else result='Paths and loops alone are excluded. At least '+(Number(margin*20000n/3000000000n)/100).toFixed(2)+'% of sites are junctions in the ensemble average.';
    const rejected=['Separable pairs excluded','Independent chains excluded','Paths and loops excluded'][i];
    $('output').innerHTML=`<h3 class="decision">${positive?rejected:'Unresolved'}</h3>
      <p>${result}</p><dl class="facts">${keyval('Exclusion requires less than',Number(threshold)/1e9)}${keyval('Margin',Number(margin)/1e9)}</dl>`;
    exported={kind:sample?'illustration':'user input',input:modes[i][1],upper:raw,
              threshold:String(Number(threshold)/1e9),excluded:positive,result};
    save.disabled=false;
  }
  function reset(){sample=true;$('upper').value=modes[Number($('testMode').value)][0];update()}
  $('testMode').onchange=reset;
  $('upper').oninput=()=>{sample=false;update()};
  $('example').onclick=reset;
  $('clear').onclick=()=>{sample=false;$('upper').value='';update();$('upper').focus()};
  update();return update;
}

// Plot an admissible assignment recorded by the integer search. The plot
// finds an orientation only. The bounds always come from the proof record.
function carbonBasis(sites) {
  const sub=(a,b)=>a.map((x,i)=>x-b[i]);
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  const inner=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const unit=v=>v.map(x=>x/Math.hypot(...v));
  const pts=sites.map(s=>s.x), edges=pts.flatMap((p,i)=>pts.slice(i+1).map(q=>sub(p,q)));
  let norm,thickness=Infinity;
  for(const a of edges) for(const b of edges){
    const v=cross(a,b);
    if(!Math.hypot(...v)) continue;
    const u=unit(v), p=pts.map(x=>inner(x,u)), gap=Math.max(...p)-Math.min(...p);
    if(gap<thickness){norm=u;thickness=gap}
  }
  const u=unit(edges.map(a=>cross(norm,a)).sort((a,b)=>Math.hypot(...b)-Math.hypot(...a))[0]);
  const v=cross(norm,u);
  let horiz,gap=-1;
  for(let k=0;k<180;k++){
    const t=k*Math.PI/180;
    const x=u.map((a,i)=>a*Math.cos(t)+v[i]*Math.sin(t));
    const g=Math.min(...edges.map(a=>Math.abs(inner(a,x))));
    if(g>gap){gap=g;horiz=x}
  }
  const back=cross(norm,horiz);
  const coords=pts.map(p=>[horiz,norm,back].map(e=>inner(e,p)));
  const centers=[0,1,2].map(i=>{
    const vs=coords.map(p=>p[i]);
    return (Math.max(...vs)+Math.min(...vs))/2;
  });
  return {thickness,coords:coords.map(c=>sub(c,centers))};
}

function carbonDrawing(w,sites,tilt){
  const {thickness,coords}=carbonBasis(sites);
  const h=w<430?198:256,t=tilt*Math.PI/180, c=Math.cos(t), s=Math.sin(t);
  const a=Math.max(...coords.map(p=>Math.abs(p[0])))+.55;
  const b=Math.max(...coords.map(p=>Math.abs(p[2])))+.55;
  const m=(h-18)/2, scale=Math.min((w/2-18)/a,(m-32)/(thickness/2+Math.max(.1,s)*b));
  const project=([x,y,z])=>[w/2+x*scale,m-(y*c+z*s)*scale];
  const bounds=thickness<1e-7?[0]:[-thickness/2,thickness/2];
  let out='';
  for(const y of bounds){
    const corners=[[-a,y,-b],[a,y,-b],[a,y,b],[-a,y,b]].map(project);
    out+=`<polygon points="${corners.map(p=>p.join(',')).join(' ')}" fill="var(--data)" fill-opacity=".055" stroke="var(--data)" stroke-opacity=".55" stroke-width="1"/>`;
    if(tilt>4) for(const fraction of [-.75,-.5,-.25,0,.25,.5,.75]){
      out+=line(...project([a*fraction,y,-b]),...project([a*fraction,y,b]),'var(--rule)');
      out+=line(...project([-a,y,b*fraction]),...project([a,y,b*fraction]),'var(--rule)');
    }
  }
  coords.forEach((p,i)=>{
    const [x,y]=project(p), z=p[1]*s-p[2]*c;
    out+=dot(x,y,8,'var(--surface)')+dot(x,y,5.6+z/b*.8,sites[i].index===28?'var(--warn)':'var(--data)')+dot(x-1,y-1.6,1.6,'var(--text)');
    out+=text(x,y+(i%2===0?-14:23),sites[i].name,'middle','blue halo');
  });
  const len=.25/.0891*scale;
  out+=line(2,h-6,len+2,h-6,'var(--muted)',1.4)+line(2,h-10,2,h-2,'var(--muted)')+
    line(2+len,h-10,2+len,h-2,'var(--muted)')+text(len+11,h-2,'0.25 nm','start');
  out+=text(w-1,h-2,tilt===0?'Edge on':tilt+'° tilt','end');
  return svg(w,h,out,'Nuclear sites in an allowed lattice placement, viewed '+tilt+' degrees from the thinnest slab edge. Scale uses the minimum allowed lattice step.');
}

function diamond(){
  const d=ref.diamond, e=d.embedding, src=ref.sources.diamond;
  const models=[
    ['48 readings · base',null,'One flat arrangement survives among '+e.counts.at(-1).toLocaleString('en-US')+' base placements. Its five carbon sites lie in one plane.'],
    ['52 readings · add site 13',e.after_13,'Four readings at site 13 eliminate the last plane. An increase from 0.55 to 0.590 Hz in the drift allowance would let a plane survive again at this stage.'],
    ['72 readings · first markers',e.after_all,'The added markers rule out any flat assignment of the five carbons under the displayed limits.'],
    ['72 readings · wider rounding',e.extra_rounding.extended,'Seven planes survive the 48 base readings with the extra rounding allowance. The 24 marker readings remove all seven.'],
    ['64 readings · omit site 19',null,'After dropping C5 and its eight readings, the four remaining carbons can lie in one plane. The later imaging study flags a frequency discrepancy at this site.'],
    ['108 readings · wider rounding',e.extra_rounding.network.all_readings,'All 108 carbon-pair readings force a three-dimensional group even after the additional rounding allowance. This is one of the thinnest allowed placements.'],
    ['108 readings · main limits',e.network.all_readings,'Any one reading can be dropped and the five carbon sites still cannot lie in one plane. The numerical distances above require all 108 readings.'],
    ['68 readings · omit 19, add four',e.network.without_19.after_four,'Add four published readings to the flat 64-reading example. Now a plane is impossible. Removing any one of these four additions lets a plane survive.'],
    ['99 readings · omit site 19',e.network.without_19.all_readings,'The full data set with site 19 and all nine of its readings omitted still requires the other four carbon sites to occupy three dimensions.'],
    ['99 readings · wider, omit 19',e.extra_rounding.network.without_19.all_readings,'A small positive bound survives the extra rounding and the removal of site 19. A 0.005 nm displacement per site could erase this width guarantee.'],
    ['107 readings · omit 9–12',null,'With wider rounding, this is the only single omission allowing a plane. Every surviving flat arrangement predicts an ideal 9–12 frequency below 0.82437674 Hz.']
  ];
  view.innerHTML=title('Diamond','Can the five carbon nuclei in one seven-qubit preparation all lie in a plane?',label('Conditional on errors','amber'))+`<div class="layout">
    ${panel('Thinnest allowed placement',`<dl class="metrics" id="carbonMetrics" aria-live="polite"></dl>
      <figure id="slab" class="art"></figure><div class="range-label"><label for="tilt">Viewing angle</label><output id="angle" for="tilt"></output></div>
      <input type="range" min="0" max="90" value="${pick.tilt}" step="1" id="tilt">
      <p id="flatResult"></p>`,'<span id="flatFlag" class="tag"></span>','major')}
    ${panel('Resonance frequencies',`${select('placement','Data and errors',models.map(m=>m[0]),pick.placement)}
      <p id="allowance"></p><p class="small">Assume the diamond lattice, a field along [111] and dipolar coupling in a 5,340–5,370 Hz coefficient band. Scale uses 0.0891 nm per coordinate step. No fitted position enters this search.</p>
      <p class="small">The picture shows one admissible placement. Diameter and thickness are separate minima and can occur in different placements.</p>
      <div class="links"><a class="external" href="#nuclei">Add the nitrogen</a><a class="external" href="#repeat">Test a repeat</a>${note('network','Deletion proof')}${source(src[3],'Frequency tables')}</div>`)}
    ${panel('Do the sites share an entangled group?',`<p>The experiment targeted a superposition of two opposite seven-qubit strings at 3.7 K. A target overlap above one half forces genuine entanglement of all seven qubits in part of every pure-state decomposition. They include five carbons, a nitrogen nucleus and an electron.</p>
      ${select('overlap','Assumed total fidelity error',d.scenarios.map((s,i)=>i?s.error_multiple+' × quoted error'+(n(s.additional_fidelity_error)?' + '+n(s.additional_fidelity_error).toFixed(2):''):'Central estimates only'),pick.overlap)}
      <dl class="facts" id="entFacts"></dl><p id="groupResult"></p>
      <p class="small">These bounds require a common prepared state in all measurement bases, the same site identities and errors covering readout, leakage, selection and drift. The budgets are sensitivity choices. A carbon-only reduced state can be separable.</p>
      <div class="links">${note('register','State proof')}${source(src[0],'Preparation data')}${source(src[5],'Site 19 caveat')}</div>`)}
    ${panel('Two readings settle the last plane',`<p>With the base errors, each reading separately leaves sites for marker 13. Requiring both leaves none for the sole flat placement.</p>
      <dl class="facts">${keyval('8–13 alone · 3.36 Hz',e.extensions_of_plane_at_13['8']+' sites')}${keyval('12–13 alone · 12.20 Hz',e.extensions_of_plane_at_13['12']+' sites')}${keyval('Both readings','0 sites')}</dl>
      <p class="small">This comparison uses the 48-reading case at 0.55 Hz. The extra rounding scenario has different survivors.</p>${note('lattice','Enumeration proof')}`)}
    ${panel('A proposed test with the electron',`<p id="assist"></p><p class="small">This is a prediction for a separate three-qubit preparation. Concurrence measures pair entanglement on a scale from zero to one. The comparison assumes ideal correction, the same input and no selection of favorable outcomes.</p>`)}
    ${panel('Separate pair preparations',`<p id="template"></p><p class="small">Each pair was addressed in its own run. Combining those connections into one simultaneous state would give a false map.</p>`)}
  </div>`;
  const update=()=>{
    const idx=pick.placement, [,b,result]=models[idx], drop=idx===4;
    const flat=idx===10?e.extra_rounding.network.one_bad_reading.exceptions['9-12']:null;
    const s=d.scenarios[pick.overlap], g=s.groups[4], small=s.groups[0];
    const order=b?b.order:flat?flat.order:drop?e.omission.order:e.order;
    const placement=b?b.width.witness:flat?flat.witness:drop?e.omission.witness:e.coplanar_placement;
    const sites=e.active_cluster_indices.filter(i=>order.includes(i)).map(i=>({
      name:Object.keys(d.join).find(key=>d.join[key].site===i),index:i,x:placement[order.indexOf(i)]
    }));
    const allowance='Each frequency may move by twice its printed error, 1.5% of its value and 0.55 Hz.'+
      ([3,5,9,10].includes(idx)?' Add 1.5 units of the last printed digit.':'');
    const lower=b?b.width.lower_nm:'0', diameter=b?b.diameter.lower_nm:null;
    exported={material:'diamond',kind:s.kind,scenario:models[idx][0],frequency_allowance:allowance,
      geometry:{sites,order,placement,thickness_nm_lower:lower,diameter_nm_lower:diameter,
        minimum_step_nm:'0.0891',coefficient_Hz:drop||flat?[5355,5355]:[5340,5370],diameter_witness:b?b.diameter.witness:null},
      seven_spin_preparation:g,assisted_pair_prediction:small,preparation_error_multiple:s.error_multiple,
      absolute_fidelity_allowance:s.additional_fidelity_error,distinct_output_templates_lower:s.distinct_output_templates_lower,
      joint_nonplanar_factor:!!b&&g.common_carbon_factor_certified,sources:src};
    $('flatFlag').textContent=b?'Plane ruled out':'Plane survives';
    $('flatFlag').className=b?'tag good':'tag amber';
    $('flatResult').textContent=result;
    $('allowance').textContent=allowance;
    $('carbonMetrics').innerHTML=metric('Thickness ≥',b?lower.slice(0,6):'0','nm')+
      metric('Diameter ≥',b?diameter.slice(0,5):dash,b?'nm':'')+metric('Carbons',sites.length);
    $('angle').value=pick.tilt===0?'Edge on':pick.tilt+'°';
    scene('slab',w=>carbonDrawing(w,sites,pick.tilt));
    $('entFacts').innerHTML=keyval('Seven-qubit overlap ≥',n(g.ghz_floor).toFixed(3))+
      keyval('Genuine seven-qubit weight ≥',pc(g.genuine_weight_lower,1));
    $('groupResult').textContent=b?'Combining these two tests forces a common entangled group with a three-dimensional carbon arrangement under the selected assumptions.':
      'The state overlap still tests seven-qubit entanglement. These frequency constraints allow the displayed carbon sites to lie in a plane.';
    $('assist').textContent='For C2 and C5, measuring the electron, correcting the phase and keeping every outcome would raise guaranteed concurrence by at least '+flo(small.pair_concurrence_gain_lower,4)+' over any deterministic strategy that loses the electron first and preserves separability.';
    $('template').textContent='The 45 pair experiments require at least '+s.distinct_output_templates_lower+' distinct prepared density operators at this error budget, assuming the same qubit labels and measurement model across runs.';
  };
  $('placement').onchange=e=>{pick.placement=Number(e.target.value);update()};
  $('overlap').onchange=e=>{pick.overlap=Number(e.target.value);update()};
  $('tilt').oninput=e=>{pick.tilt=Number(e.target.value);update()};
  update(); return update;
}

function siteBars(w,values,picked){
  const left=86,right=w-38,cap=15,step=(right-left)/cap;
  let a='';
  for(const [i,kind] of ['One axis','Two axes','Three axes'].entries()){
    const y=23+i*47;
    a+=text(0,y+4,kind,'start',i===picked?'blue':'')+text(w-3,y+4,values[i],'end',i===picked?'blue':'');
    for(let j=0;j<cap;j++){
      a+=dot(left+step*(j+.5),y,Math.min(6,step*.34),
        j<values[i]?(i===picked?'var(--data)':'var(--muted)'):'var(--rule)');
    }
  }
  return svg(w,141,a,'Required sites by response. One axis '+values[0]+', two axes '+values[1]+', three axes '+values[2]+'.');
}
function sr2cuo3(){
  const src=ref.sources.sr2cuo3, tab=ref.sr2cuo3;
  const cases=tab.rows.slice(0,7).map(r=>Math.round(n(r.retain)*100)+'% retained · '+Math.round(n(r.tail)*100)+'% extra'+(n(r.debit)?' · −0.1':''));
  const labels=['One spin axis','Two perpendicular axes','Mean over three axes'];
  const query=(i,j,k)=>pick.strict?tab.rows[7*i+j].bounds[k]:record.orbital_inclusive[7*i+j][k];
  view.innerHTML=title('Sr₂CuO₃','How many sites must share a group if a site can also carry no spin?',label('X-ray sensitivity','amber'))+`<div class="layout">
    ${panel('Minimum group size',`<dl class="metrics" id="orbitalMetrics" aria-live="polite"></dl>
    <figure class="art" id="siteBars"></figure>
    <p id="orbitalResult"></p><p class="small">Each dot counts one site. The calculation allows holes in a group and multiple chains. It makes no assignment of individual atoms to the group.</p>`,'<span id="orbitalTag" class="tag"></span>','major')}
    ${panel('Transfer from the published ratio',`${select('orbitalTemp','Sample temperature',['35 K','220 K'],pick.oxideTemp)}
      ${select('response','Spin response',labels,pick.response)}
      ${select('retention','Numerator retained and extra total',cases,pick.retention)}
      <label class="check"><input id="strict" type="checkbox" ${pick.strict?'checked':''}>Use the strict reported inequality</label>
      <p class="small" id="orbitNote"></p>`)}
    ${panel('Which assumptions matter?',`<p>A spinless site reduces both the filtered magnetic signal and the total magnetic intensity. Dividing one by the other cancels the unknown active fraction. Missing signal in the denominator still matters.</p>
      <p>The study reports values above 6 and 4 near half a reciprocal lattice unit. These statements rely on the model used to isolate the spin response in resonant inelastic X-ray scattering. A three-axis reading of one measured component requires spin isotropy.</p>
      <p id="oxideSpan"></p><div class="links">${note('occupancy','Proof and conventions')}${source(src[0],'Experimental report')}</div>`)}
    ${panel('Compare both temperatures',`<div id="orbitalTable"></div>
      <p class="small">Both rows use the selected error limits. A smaller lower bound at 220 K cannot establish a loss of entanglement.</p>
      <p class="small">The site model allows one spin doublet and spinless sectors at each orbital. These are bounds on sites in a product decomposition, with charge fluctuations retained.</p>`)}
    </div>`;
  const update=()=>{
    const {oxideTemp:i,response:k,retention:j}=pick;
    const b=query(i,j,k),row=tab.rows[7*i+j],ge=b.ratio_strict?'&gt;':'≥';
    const compare=[0,1,2].map(z=>query(i,j,z).depth_lower);
    const span=((b.depth_lower-1)*.39).toFixed(2);
    exported={material:'Sr2CuO3',kind:'reported threshold sensitivity',temperature_K:row.temperature_K,...b,
      site_counts:compare,span_nm_if_one_chain:span,sources:src};
    $('orbitalTag').textContent=row.temperature_K+' K';
    $('orbitalMetrics').innerHTML=metric('Group size ≥',b.depth_lower,'sites')+
      metric('Input ratio',ge+' '+b.reported_bound)+metric('After errors',ge+' '+b.ratio_lower);
    scene('siteBars',w=>siteBars(w,compare,k));
    $('orbitalResult').textContent='For '+labels[k].toLowerCase()+', any explanation confined to groups of '+(b.depth_lower-1)+' sites or fewer has ratio at most '+b.previous_cap+'. These assumptions exceed that ceiling.';
    $('orbitNote').textContent=(pick.strict?'The strict statement must survive the transfer at the actual ratio.':'The reported threshold is treated as inclusive.')+' Extra total is measured relative to seen signal.'+(n(row.debit)?' Subtract 0.1 before rescaling.':'');
    $('oxideSpan').textContent='With a single chain or exact transverse averaging, one factor must cover at least '+(b.depth_lower-1)+' steps on one chain ('+span+' nm at nominal spacing). The scan alone leaves interchain alternatives open.';
    $('orbitalTable').innerHTML=table(['Sample','One','Two','Three'],[0,1].map(x=>[tab.settings[x][0]+' K',...[0,1,2].map(z=>query(x,j,z).depth_lower)]));
  };
  for(const [id,p] of [['orbitalTemp','oxideTemp'],['response','response'],['retention','retention']]){
    $(id).onchange=e=>{pick[p]=Number(e.target.value);update()};
  }
  $('strict').onchange=()=>{pick.strict=$('strict').checked;update()};
  update();return update;
}

function swapTimeline(w,b) {
  const x0=27,right=w-7,x=v=>x0+(right-x0)*v/(8*Math.log(1.30));
  let z='';
  for(const [i,name] of ['E','O'].entries()){
    const y=33+i*48,split=x(Math.log(i?5:3));
    z+=text(5,y+4,name,'start')+line(x0,y,split,y,'var(--control)',9)+line(split,y,right,y,'var(--data)',9);
    z+=dot(split,y,4.5,'var(--text)')+text(split,y-14,i?'ln 5':'ln 3');
  }
  for(const v of [0,.5,1,1.5,2])z+=line(x(v),105,x(v),110)+text(x(v),126,v);
  z+=line(x(b),20,x(b),103,'var(--warn)',1.6)+text(x0,151,'Hotter','start')+text(right,151,'Colder','end');
  return svg(w,156,z,'Inverse temperature times 16 J. Entanglement begins beyond log three for E and log five for O. Selected value '+b.toFixed(4)+'.');
}
function swaps(){
  view.innerHTML=title('Two hidden thresholds','An eight-spin example of different entanglement behind identical spin spectra.',label('Exact models'))+`<div class="layout">
    ${panel('One spectrum, two different answers',`<dl class="metrics swapMetrics" id="hidden" aria-live="polite"></dl>
    <figure class="art" id="swapBands"></figure>
    <div class="range-label"><label for="chill">Inverse temperature · 16J / kT</label><output id="tempB" for="chill"></output></div>
    <input type="range" id="chill" min="0" max="${record.swaps.length-1}" step="1" value="${pick.chill}">
    <div class="seg" id="swapChoices"><button data-i="30">Hot</button><button data-i="50">Between thresholds</button><button data-i="75">Cold</button></div>
    <p class="small">Black marks entanglement between the legs. Gray marks separability. The vertical line moves with temperature. Decisions use fractions at zero field.</p>`,'','major')}
    ${panel('Why the difference is invisible',`<p>Each rung carries two spins. Exchanging the two on any one rung turns model E into O. A measurement that misses that rung sees identical dynamics.</p>
      <p>Even all three-spin correlation functions miss this change. The equality holds with arbitrary external fields shared by the two spins of each rung. The displayed thresholds assume zero field.</p>
      <p class="small">These Hamiltonians contain four-spin interactions. They illustrate a limit on inference. They do not describe a measured material.</p><div class="links">${note('rungs','Theorem and proof')}<a class="external" href="#limits">Other examples</a></div>`)}
    ${panel('Reach all four rungs',`<p>Measure the product of the four Pauli X outcomes on the first leg. For these models its expectation is zero in O and positive in E at finite temperature.</p>
      <dl class="facts" id="contrastFacts"></dl><p class="small">This separates the two named models. On an unknown material the same measurement alone cannot establish entanglement.</p>`)}
    ${panel('Test entanglement directly',`<p>Select the two positive Pauli parities on each leg locally. A conditional Bell fidelity above 0.25 excludes separable legs for any input, given valid local operations and nonzero success probability.</p>
      <dl class="facts" id="selectionFacts"></dl><p class="small">The fidelity tests a maximally entangled state of two four-level systems. Displayed values are model predictions.</p>`)}
    </div>`;
  const update=()=>{
    const r=record.swaps[pick.chill],b=8*Math.log(n(r.boltzmann_ratio));
    $('hidden').innerHTML=metric('Model E',r.E)+metric('Model O',r.O)+metric('Spin spectra','Identical');
    $('tempB').value=b.toFixed(4);
    $('chill').setAttribute('aria-valuetext',b.toFixed(4)+' in inverse temperature units');
    for(const el of document.querySelectorAll('[data-i]'))el.setAttribute('aria-pressed',Number(el.dataset.i)===pick.chill);
    $('contrastFacts').innerHTML=keyval('Model E · product mean',n(r.Pauli_contrast).toFixed(6))+
      keyval('Model O · product mean','0')+keyval('Sufficient error per model',pick.chill?'&lt; '+r.sufficient_error_strictly_below:'No contrast');
    $('selectionFacts').innerHTML=keyval('E · selection probability',n(r.E_local_selection_probability).toFixed(5))+
      keyval('E · conditional fidelity',n(r.E_conditional_fidelity).toFixed(5))+keyval('E · above 0.25',r.E==='entangled'?'Yes':'No');
    scene('swapBands',w=>swapTimeline(w,b));
    exported={kind:'constructed thermal states',fields:'zero',units:'boltzmann_ratio = exp(2 J/kT)',
      measured_operator:'Pauli X on every site of leg A',...r};
  };
  $('chill').oninput=e=>{pick.chill=Number(e.target.value);update()};
  $('swapChoices').onclick=e=>{if(e.target.dataset.i!==undefined){pick.chill=Number(e.target.dataset.i);$('chill').value=String(pick.chill);update()}};
  update();return update;
}

// Replay exact squared-frequency comparisons on prechecked placements.
function repeatBand(f,witness){
  const p=i=>witness[f.order.indexOf(i)];
  const delta=p(9).map((v,i)=>BigInt(v-p(12)[i]));
  const D=delta.reduce((q,v)=>q+v*v,0n),s=delta.reduce((q,v)=>q+v,0n);
  const factor=(s*s-D)**2n*unit**2n;
  return [5340n**2n*factor,5370n**2n*factor,D**5n];
}
function repeat(){
  const e=ref.diamond.embedding,wide=e.extra_rounding.network,flat=wide.one_bad_reading.exceptions['9-12'];
  view.innerHTML=title('Test a measurement','In a carbon-only analysis, can a repeat eliminate the last flat arrangement?',label('Diamond · 9–12'))+testNav()+`<div class="layout">
    ${panel('True dipolar magnitude',`<div class="inputs">${inputBox('fmin','Lower bound (Hz)','1.7972')}${inputBox('fmax','Upper bound (Hz)','3.2428')}</div>
      <p>Enter bounds on the ideal coupling after calibration and systematic effects. A blank upper limit is allowed. Use up to nine decimal places.</p>
      <div class="links"><button id="published">Published example</button><button id="planar">Flat example</button><button id="clear">Clear</button></div>
      <p class="decision" id="repeatResult" aria-live="polite"></p><p id="repeatDetail"></p>`)}
    ${panel('One carbon-only exception',`<p>Two more measurements involving nitrogen remove this exception. <a href="#nuclei">See the 110-pair result</a>.</p><p>The wider carbon-only limits exclude a plane after 107 of the 108 possible single deletions. Only dropping the 9–12 reading permits a plane.</p>
      <dl class="facts">${keyval('Flat coupling ≥','0.81977127 Hz')}${keyval('Flat coupling ≤','0.82437674 Hz')}${keyval('Surviving carbon tuples',flat.planar_carbon_tuples.length)}</dl>
      <div class="links"><a class="external" href="#diamond">Inspect the geometry</a>${note('network','Deletion proof')}</div>`)}
    ${panel('How to interpret the test',`<p>Assume at most one arbitrary bad reading among the 108 originals. All other readings must meet the wider joint limits of the dipole model. A trusted independent repeat of imaging pair 9–12 can rule out the remaining planes.</p>
      <p>The published example applies those same limits to 2.52(6) Hz. It illustrates the expected margin. It uses the original reading again and provides no independent replication.</p>
      <p>The geometric test alone says nothing about the quantum state. The separate seven-spin overlap and label checks are essential.</p>`)}
    ${panel('Reproduce the interval',`<pre id="again"></pre><p class="small">The command line and this page compare squared bounds. They also check that the input admits at least one of the stored example configurations before returning an exclusion.</p>`)}
    </div>`;
  const update=()=>{
    const ll=$('fmin').value.trim(),hh=$('fmax').value.trim();
    const low=decimal(ll),high=hh?decimal(hh):null;
    const invalid=low===null||low<0n||(hh!==''&&(high===null||high<low));
    save.disabled=invalid;
    if(invalid){
      exported=null;$('again').textContent='Enter a valid interval.';
      $('repeatResult').textContent='Check the interval';
      $('repeatDetail').textContent='Use a nonnegative lower bound. Any upper bound must be at least as large.';return;
    }
    const fits=([a,b,c])=>low**2n*c<=b&&(high===null||high**2n*c>=a);
    const possible=fits(repeatBand(flat,flat.witness));
    let success=null;
    for(const [name,section] of [['network',e.network],['extra_rounding.network',wide]]){
      const opt=section.all_readings;
      for(const metric of ['width','diameter']){
        if(!success&&fits(repeatBand(opt,opt[metric].witness)))success=name+'.all_readings.'+metric;
      }
    }
    const status=possible?'admitted':success?'excluded':'feasibility unverified';
    $('repeatResult').textContent=possible?'A plane is possible':success?'Plane ruled out':'Check joint feasibility';
    $('repeatDetail').textContent=possible?'An allowed planar arrangement can satisfy these bounds. This leaves the physical geometry open.':success?
      'No five-carbon plane can satisfy this bound if at most one original reading failed. A stored three-dimensional placement satisfies the remaining conditions.':
      'The interval misses the planar prediction, but the short list of checked examples supplies no joint match. Check calibration or run a full search.';
    $('again').textContent='quantum-ruler remeasure --lower '+fmt(low,unit,9)+(high===null?'':' --upper '+fmt(high,unit,9));
    exported={kind:'repeat-measurement sensitivity',pair:'9-12',lower_Hz:ll,upper_Hz:hh||null,
      hypothesis:'one arbitrary bad original reading with wider rounding on the remainder',status,
      witness:possible?'extra_rounding.network.one_bad_reading.exceptions.9-12':success,
      plane_band_Hz:flat.prediction_Hz};
  };
  const fill=(l,h)=>{$('fmin').value=l;$('fmax').value=h;update()};
  for(const id of ['fmin','fmax'])$(id).oninput=update;
  $('published').onclick=()=>fill('1.7972','3.2428');
  $('planar').onclick=()=>fill('0.820','0.823');
  $('clear').onclick=()=>fill('','');
  update();return update;
}

function limitView(){
  const rec=record.twins,b=rec.band,e=rec.endpoint, comparison=rec.exchange_twins.find(x=>x.boltzmann==='1/2');
  const rows=b.dispersion;
  exported=rec;
  view.innerHTML=title('Identical spectra','Which measurements can tell two explanations apart?',label('Constructed states'))+`<div class="layout">
    ${panel('Two states, one longitudinal response',`<p>One state separates into two quantum chains with shared classical randomness. In the other, nearly every member of any pure-state ensemble must involve all 64 spins in a single entangled group.</p>
      <figure class="art" id="twinPlot"></figure>
      <div class="range-label"><label for="wave">Wavevector in units of π</label><output id="waveValue" for="wave"></output></div>
      <input id="wave" type="range" min="0" max="${rows.length-1}" step="1" value="${pick.wave}">
      <dl class="facts" id="twinFacts"></dl><p class="small">Energy in meV. Both predict this same pole. Its shape samples a DIMPY fit at an arbitrary intensity scale. The models match each other exactly at every energy in this spin component.</p>`,label('32 rungs · 100 mK'),'major')}
    ${panel('What is hidden?',`<p>A phase operation ties all 64 spins together while commuting with the spin component being measured. Even perfect measurements of that component miss the change.</p><p>The entangled partner still has separable reduced pairs. The two models allow long-range many-spin interactions. Neither is a microscopic identification of DIMPY.</p>
      <p class="small">Additional positive signal from excited states below 3 meV is bounded by 1.2 × 10⁻¹⁴ per mode in the stated normalization. Substantial signal at 4 meV remains outside the plotted band.</p>
      <div class="links"><a class="external" href="#swaps">Try two hidden thresholds</a>${note('limits','Four constructions')}${source(ref.sources.dimpy[2],'Source fit')}</div>`)}
    ${panel('A physical alternative for the endpoint data',`<p>A separate rotationally invariant model with two rungs fits the two uncalibrated endpoint constraints. Its folded mass ratio is about 18. The corresponding coefficient, about 5.94 meV, falls inside the permitted 5.41 to 6.49 meV.</p>
      <p>Its legs are separable. It also predicts another weak transition at π between ${e.extra_odd_transition_meV[0]} and ${e.extra_odd_transition_meV[1]} meV. Additional observations could challenge this example.</p>
      <div class="links"><a class="external" href="#scans">Try a parity measurement</a><a class="external" href="#dimpy">DIMPY bounds</a></div>`)}
    ${panel('Even all three axes can miss a change',`<p>In a 16-spin construction, switching which blocks interact changes leg entanglement while preserving every zero-field, two-time spin spectrum at every temperature.</p>
      <p>A correlation between two bonds can expose the difference. At thermal factor ${comparison.boltzmann} the crossing arrangement exceeds its separability limit by ${comparison.bond_test_margin}. This example permits four-spin interactions.</p>`)}
    </div>`;
  const update=()=>{
    const q=rows[pick.wave];
    const pole=v=>(n(v.energy_meV[0])+n(v.energy_meV[1]))/2;
    const intensity=v=>n(v.bright_probability[0])*n(b.per_mode_pole_multiplier_lower);
    $('waveValue').value=q.q_over_pi;
    $('twinFacts').innerHTML=keyval('Leg-separable pole',pole(q).toFixed(4)+' meV')+
      keyval('Entangled pole',pole(q).toFixed(4)+' meV')+
      keyval('Vacuum line mass ≥',flo(intensity(q),6));
    scene('twinPlot',w=>plot(w,rows.map(v=>[n(v.q_over_pi),pole(v)]),pick.wave,[0,.25,.5,.75,1],[0,1,2,3],
      {line:true,alt:'Same sampled excitation energy for both longitudinal models, from zero to π.'}));
    exported={...rec,selected_index:pick.wave};
  };
  $('wave').oninput=e=>{pick.wave=Number(e.target.value);update()};
  update();return update;
}

function probeView(){
  const p=record.finite_probe;
  view.innerHTML=title('Search for a spatial pattern','Can a shaped probe detect a group even when every reduced pair is separable?',label('Simulation'))+`<div class="layout">
    ${panel('Ten signed probe weights',`<div class="seg" id="strategy"><button data-s="0">Uniform magnitudes</button><button data-s="1">Optimized magnitudes</button></div>
      <figure class="art" id="weightPlot"></figure><dl class="metrics" id="weightMetrics" aria-live="polite"></dl>
      <p class="decision" id="weightResult"></p><p class="small">Numbers under the bars are lattice offsets. Weights alternate signs. A larger magnitude gives that site more influence.</p>`,'','major')}
    ${panel('The target pattern',`<p>Translate the ten-site probe along the chain. Ask whether one factor ever meets at least three of its sites spanning four lattice steps. Nearest-neighbor and longer-range pairs can all be separable.</p>
      <p>The example uses diluted eight-spin singlets. Every input moment may vary by 1/3000. The optimizer searches within this uncertainty. A second calculation checks the proof using fractions.</p>
      <div class="links">${note('probes','Proof and algorithm')}${source(agentRoot+'/blob/v'+version+'/examples/window.json','Test input')}</div>`)}
    ${panel('What was optimized?',`<p>The selected probe is within one billionth of the best guaranteed score for the interval data. The fraction of translations meeting the target has its own bound. The search does not prove that this fraction is optimal.</p><p>The control is a mathematical state with a known answer. For a material, the measurement must supply the required spin response and spatial averaging.</p>`)}
    ${panel('Run both controls',`<pre>python -m quantum_ruler verify \\
 examples/window.json \\
 reports/window.json</pre><div class="links">${source(agentRoot+'/blob/v'+version+'/examples/ring.json','Partial spectrum input')}<a class="external" href="#guide">Back to guide</a></div>`)}
  </div>`;
  const update=()=>{
    const opt=pick.probe===1,weights=opt?p.weights.map(x=>x/1000000):p.weights.map(x=>Math.sign(x));
    const score=opt?p.box_score_lower:p.alternating_box_score_lower;
    document.querySelectorAll('[data-s]').forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.s)===pick.probe));
    $('weightMetrics').innerHTML=metric('Score ≥',flo(score,5))+metric('Ceiling',p.null_upper)+
      metric('Fraction ≥',opt?pc(p.fraction_display,4):dash);
    $('weightResult').textContent=opt?'A common group is required in at least 0.8302% of translated windows.':'These weights leave the proposed restriction open.';
    scene('weightPlot',w=>{
      const step=w/weights.length;
      let a=line(0,74,w,74,'var(--muted)');
      weights.forEach((v,i)=>{
        const x=(i+.5)*step;
        a+=`<rect x="${x-step*.26}" y="${74-65*Math.max(v,0)}" width="${step*.52}" height="${65*Math.abs(v)}" rx="2" fill="${v>0?'var(--data)':'var(--warn)'}"/>`;
        a+=text(x,161,p.positions[i]);
      });
      return svg(w,170,a,'Relative weights at ten alternating sites. '+weights.join(', '));
    });
    exported={...p,displayed_weights:weights,displayed_score_lower:score,displayed_strategy:opt?'optimized':'uniform',
      displayed_status:opt?p.status:'unresolved'};
  };
  $('strategy').onclick=e=>{if(e.target.dataset.s!==undefined){pick.probe=Number(e.target.dataset.s);update()}};
  update();return update;
}


const studyPairs = {
  bpcb:[['bpcb','Two-rung models'],['plateau','Magnetization plateau']],
  dimpy:[['dimpy','Ladder length'],['pair-map','Two-spin map'],['thermal','Temperature and field'],['sweep','Magnetic sweep']],
  kybse2:[['kybse2','KYbSe₂ neutron peak'],['levels','K and Rb calorimetry']],
  diamond:[['diamond','Five carbons'],['nuclei','With nitrogen'],['gradient','Field challenge'],['echo','Room-temperature echo']],
  germanium:[['germanium','Pair order and rank'],['routing','Diagonal experiment']],
  copper:[['copper','Individual bonds'],['line-scan','Neutron scan'],['series','Seven temperatures'],['change','Same bonds'],['pair-heat','One thermal pair'],['bridges','Two dimers']]
};
const related={plateau:'bpcb','line-scan':'copper','pair-map':'dimpy',thermal:'dimpy',levels:'kybse2',series:'copper',change:'copper','pair-heat':'copper',routing:'germanium',sweep:'dimpy',nuclei:'diamond',gradient:'diamond',echo:'diamond',bridges:'copper'};
function studyLinks(){
  const parent=related[route]||route,pair=studyPairs[parent];
  if(!pair)return '';
  return `<nav class="studyLinks" aria-label="Study">${join(pair.map(([id,t])=>`<a href="#${id}" ${route===id?'aria-current="page"':''}>${t}</a>`))}</nav>`;
}
function binder(draw,actions){
  for(const [id,action] of Object.entries(actions)){
    const node=$(id);
    node[node.tagName==='SELECT'?'onchange':'oninput']=e=>{action(e?.target?.value??node.value);draw()};
  }
  draw();return draw;
}
function quartetDrawing(width,mode){
  const w=Math.max(width,245),xs=[.12,.32,.68,.88].map(f=>w*f);
  let o='';
  const shell=(left,right,ink,fill)=>`<rect x="${left}" y="21" width="${right-left}" height="80" rx="32" fill="${fill}" stroke="${ink}" stroke-width="1.3"/>`;
  if(mode==='cold')o+=shell(xs[0]-.09*w,xs[3]+.09*w,'var(--data)','#f8f8f8');
  else if(mode==='warm'){
    for(let j of [0,2])o+=shell(xs[j]-.09*w,xs[j+1]+.09*w,'var(--pos)','#eeeeee');
    o+=`<path d="M${w/2} 13v96" stroke="var(--pos)" stroke-dasharray="3 4"/>`;
  }
  for(let i=0;i<4;i++){
    if(i%2===0)o+=line(xs[i],61,xs[i+1],61,'var(--muted)',2);
    if(i===1)o+=`<path d="M${xs[i]} 61h${xs[i+1]-xs[i]}" stroke="#5c5c5c" stroke-dasharray="3 5"/>`;
    o+=dot(xs[i],61,10,'#d5d5d5')+dot(xs[i],61,5.5,mode==='warm'?'var(--pos)':'var(--data)')+text(xs[i],44,'ABCD'[i]);
  }
  o+=text((xs[0]+xs[1])/2,125,'Dimer 1')+text((xs[2]+xs[3])/2,125,'Dimer 2');
  return svg(w,140,o,mode==='cold'?'One entangled four-spin marginal. No pair claim is drawn.':
    mode==='warm'?'The state separates across the cut between dimers AB and CD.':'Two neighboring dimers. Their joint state is unresolved.');
}

function bridges(){
  const d=ref.bridges,profiles=Object.keys(d.models),temps=d.inputs.temperatures_K;
  let i=3,j=0,k=0;
  view.innerHTML=title('Two dimers in copper nitrate','Can four spins be entangled when each pair across the gap is separable?',tagModel)+`<div class="layout">
   ${panel('The four spins left after tracing out the rest',`<dl class="metrics" id="bridgeNumbers"></dl>
    <figure id="fourSites" class="art"></figure>
    <p class="decision" id="bridgeStatus" aria-live="polite"></p><p id="bridgeReason"></p>`,'','major')}
   ${panel('Temperature and exchanges',`<div class="range-label"><label for="bridgeT">Temperature</label><output id="bridgeTV"></output></div>
    <input type="range" min="0" max="11" value="3" id="bridgeT">
    <div class="seg" id="bridgeStops">${join([3,6,10].map(k=>`<button data-bt="${k}">${n(temps[k])} K</button>`))}</div>
    ${select('bridgeFit','Exchange hypothesis',['Dispersion fit','Narrower bandwidth','Effective chain'],0)}
    <dl class="facts" id="bridgeParams"></dl><p id="bridgeScope" class="small"></p>`)}
   ${panel('Does the measured work fit?',`<p>The published 270 mK work estimate gives a proposed upper endpoint of −0.170 meV per spin. Compare it with independent energy floors. This tests a shared exchange reference and sample model.</p>
    ${select('bridgeAllowance','Extra upward allowance',['None','0.001 meV per spin','0.004 meV per spin'],0)}
    <div id="bridgeAudit"></div><p id="workReason" class="small"></p>
    <div class="links">${source(d.inputs.sources[0],'Work estimate')}${note('bridges','Model and checks')}</div>`,label('Consistency'))}
   ${panel('What the bond data allow',`<p>Two singlets satisfy the printed correlation bands. So does a state whose two measured correlations require <strong>22.87%</strong> genuine four-spin weight. This fit leaves the choice open.</p>
    <p>A stronger measurement uses three spin channels sharing one unknown gain.</p><div class="links"><a class="external" href="#quartet">Test two correlations</a>${source(d.inputs.sources[2],'Bond fits')}${note('quartet','Exact minimum')}</div>`)}
  </div>`;
  function draw(){
    const key=profiles[j],h=d.inputs.scenarios[key],row=d.models[key][i],cold=row.low_temperature,hot=row.high_temperature;
    const mode=cold.four_spin==='genuine'?'cold':hot.between_dimers==='separable'?'warm':'open';
    const temp=n(temps[i])+' K';
    $('bridgeTV').value=temp;$('bridgeT').value=i;$('bridgeT').setAttribute('aria-valuetext',temp);
    document.querySelectorAll('[data-bt]').forEach(t=>t.setAttribute('aria-pressed',Number(t.dataset.bt)===i));
    $('bridgeNumbers').innerHTML=metric('Genuine weight ≥',pc(cold.four_spin_weight_lower,2))+metric('Triplet share ≤',fmt(decimal(cold.mean_triplet_upper)*100n,unit,2,true)+'%')+metric('Warm cost ≤',hot.two_dimer_cost_upper?fmt(decimal(hot.two_dimer_cost_upper),unit,3,true):dash);
    scene('fourSites',w=>quartetDrawing(w,mode));
    const pair=cold.cross_pairs_if_symmetric==='separable';
    $('bridgeStatus').textContent=mode==='cold'?'Genuine four-spin entanglement':mode==='warm'?'Separable between the two dimers':'Both possibilities remain open';
    $('bridgeReason').textContent=mode==='cold'?(pair?'If the dimers are equivalent and the state has spin rotation symmetry, all four cross pairs are separable. ':'Cross-pair separability is open here. ')+
      'The four-spin lower bound applies to the exchange-weighted mean. It covers every quartet individually only with equivalence.':
      mode==='warm'?'The warm cost is at most one. An independent expansion proves separability across the cut. '+(hot.all_pairs==='separable'?'Every two-spin marginal is also separable.':'The within-dimer check remains open.'):
      'The low-temperature weight floor is zero and the high-temperature separation test has yet to pass. This interval does not locate a phase transition.';
    $('bridgeParams').innerHTML=keyval('Strong (meV)',h.strong_meV.join(' – '))+keyval('Along chain (meV)',h.along_meV.join(' – '))+keyval('Other links per spin ≤',h.other_per_spin_meV+' meV');
    $('bridgeScope').textContent='Zero field, scalar exchanges, no extra Hamiltonian terms. Fitted values stand in for bare interactions and the link budgets are assumed.';
    const audit=d.audit[key][k],checks=[audit.ground_interpretation,audit.isothermal_interpretation,audit.relative_work];
    $('bridgeAudit').innerHTML=table(['Reading','Floor (meV)','Verdict'],checks.map((v,t)=>[['Ground','Isothermal','Relative'][t],v.floor_meV_per_spin,v.status]));
    $('workReason').textContent='Absolute endpoint '+n(audit.upper_meV_per_spin).toFixed(3)+' meV per spin. The relative row subtracts the printed reference, testing only the magnetic term against '+n(audit.relative_work.upper_meV_per_spin).toFixed(4)+' meV per spin. '+(checks.some(v=>v.status==='incompatible')?'A conflict rules out using those hypotheses together.':'The comparison leaves the hypotheses open.')+' The integral is separate from the entanglement calculation.';
    exported={material:'Copper nitrate',kind:'conditional model and separate audit',parameters:h,model:row,audit,bond_fit:d.two_bond_fit,sources:d.inputs.sources};
  }
  $('bridgeStops').onclick=e=>{if(e.target.dataset.bt){i=Number(e.target.dataset.bt);draw()}};
  return binder(draw,{bridgeT:x=>i=Number(x),bridgeFit:x=>j=Number(x),bridgeAllowance:x=>k=Number(x)});
}

function photonGraph(width,data,theme){
  const w=Math.max(246,Math.floor(width)),x=j=>43+(w-58)*j/24,y=t=>181-(t-5300)*.068;
  const ink=['var(--data)','var(--pos)'][theme];
  let o='';
  for(const v of [5400,6000,6600,7200])o+=line(43,y(v),w-15,y(v))+text(36,y(v)+4,v,'end');
  for(let j of [0,4,8,12,16,20,24])o+=text(x(j),202,2*j);
  const curve=Array.from({length:241},(_,k)=>x(k/10)+','+y(6498-673*Math.cos(k*Math.PI/40)-76*Math.sin(k*Math.PI/40))).join(' ');
  o+=`<polyline points="${curve}" stroke="${ink}" stroke-width="2.3" fill="none"/>`;
  for(let [i,r] of data.entries()){
    const scale=100000/r.exposures,yy=y(r.photons*scale);
    o+=line(x(i),y(r.window[0]*scale),x(i),y(r.window[1]*scale),'#959595',1);
    o+=dot(x(i),yy,4,'#ffffff')+dot(x(i),yy,2.7,'#080808');
  }
  return svg(w,215,o,'Twenty-five measured photon rates. The two candidate states have the same sinusoidal mean curve at every phase.');
}

function echo(){
  const d=ref.echo;let theme=0;
  view.innerHTML=title('Room-temperature diamond','Which state produced the photon scan?',label('Detector counts'))+`<div class="layout">
    ${panel('One curve, two possible states',`<div class="seg" id="echoCases"><button data-echo="0">Separable mixture</button><button data-echo="1">Maximally entangled</button></div>
    <figure id="photons" class="art"></figure><p class="small">Nuclear pulse repeats → &nbsp; Counts per 100,000 exposures. Dots mark measured rates. Bars span simultaneous Poisson bands for the pooled lines. The curve is the candidate mean.</p>
    <p id="echoExplanation" aria-live="polite"></p>`,'','major')}
    ${panel('Raw acquisition',`<dl class="facts">${keyval('Photon counts','174,549')}${keyval('Counter intervals','2,699,997')}${keyval('Unobserved intervals','3')}${keyval('Calibration lines','2')}${keyval('Phase settings','25')}${keyval('Observed contrast',d.contrast.point)}</dl>
    <p>Each segment ends with one missing interval. We correct the last line’s exposure and verify every recorded line identifier.</p>
    <div class="links">${source(d.source.sources[0],'Detector file')}${note('echo','Count reduction')}</div>`)}
    ${panel('What this readout misses',`<p>In the ideal circuit, the same electron axis sees identical correlations from both states. Even the individual spin states match. The choice remains open after checking all 81 segment counts under the Poisson model.</p>
     <p>This tests a single preparation readout. Independent initialization and gate evidence in the source study could constrain the alternatives. This register is distinct from the cryogenic seven-spin sample.</p><div class="links">${source(d.source.sources[2],'Experiment')}${source('https://arxiv.org/html/2508.08465v1','Pulse sequence')}${note('echo','Proof of ambiguity')}</div>`)}
    ${panel('Change the measurement',`<p>Repeat the scan and add a perpendicular electron readout at <strong>20 and 28</strong> nuclear pulse repeats. A first contrast of at least 0.48 needs a second contrast above 0.52 plus twice the combined bias. The long scan needs its own pulse-error budget.</p>
    <div class="links"><a class="external" href="#tags">Test the two contrasts</a>${note('tags','Pulse design')}</div>`,label('Design','amber'))}
    </div>`;
  function draw(){
    document.querySelectorAll('[data-echo]').forEach(t=>t.setAttribute('aria-pressed',Number(t.dataset.echo)===theme));
    scene('photons',w=>photonGraph(w,d.lines.slice(2),theme));
    $('echoExplanation').textContent=(theme?'A coherent superposition gives a maximally entangled state.':'A random choice of two product states gives a separable mixture.')+' The curve stays fixed when you switch states. Each pooled count is within 1.56 Poisson standard deviations of this same model.';
    exported={...d,selected_candidate:d.candidate.matched_states[theme]};
  }
  $('echoCases').onclick=e=>{if(e.target.dataset.echo){theme=Number(e.target.dataset.echo);draw()}};
  draw();return draw;
}


function sweep(){
  const d=ref.magnetometry,design=record.sweep.results,pulse=record.pulse.results;
  let fit=0,t=3,j=0,axis=0;
  view.innerHTML=title('DIMPY magnetic sweep','How much magnetic work would exclude independent chains?',label('Design','amber'))+`<div class="layout">
   ${panel('Required center of the pickup signal',`<dl id="sweepNumbers" class="metrics" aria-live="polite"></dl>
    <div id="workTable"></div><p id="workCaption"></p>`,label('Isotherm'),'major')}
   ${panel('Calibration and model',`${select('sweepT','Temperature cap',['Zero entropy charge','0.070 K','0.300 K','0.480 K','1.500 K'],t)}
    ${select('sweepModel','Interaction allowance',['Ideal exchange','Extra 0.002 meV per spin','Anisotropy + 0.0045 meV per spin'],fit)}
    ${select('sweepG','a-axis conversion',['Resonance · 2.125–2.135','Magnetization fit · 2.17'],axis)}
    <p class="small" id="sweepScope"></p>`)}
   ${panel('One synthetic trace, twelve fields',`<div class="range-label"><label for="sweepField">Target field</label><output id="sweepFV"></output></div>
    <input id="sweepField" type="range" min="0" max="11" step="1" value="0">
    <figure id="sweepRuler" class="art"></figure><p id="sweepResult" class="decision"></p>
    <p class="small">This illustration has fixed settings independent of the table above. The isotherm is at 0.48 K, the exchange field is at most 30.05 T and extra terms cost at most 0.002 meV per spin. Removing the within-bin mean fields leaves even zero field open.</p>
    <div class="links">${source(agentRoot+'/blob/v'+version+'/examples/sweep.json','Input record')}${note('sweep','Sweep proof')}</div>`,label('Design'))}
   ${panel('What the published pulse gives',`<p>A 1.5 K sweep reached 52 T along the ladder. Its reported upper critical field is 30(1) T. A calibrated, time-ordered pickup integral with thermal limits is still missing here.</p>
    <p>Keep the order of repeated field crossings. In a separable control with three visits to 20 T, sorting by field would give a false positive. All three correct tests stay open.</p>
    <div class="links">${source(d.inputs.sources[0],'Pulse')}${source(d.inputs.sources[2],'Calibration')}${source(agentRoot+'/blob/v'+version+'/examples/pulse.json','Control')}</div>`,label('Open','amber'))}
   </div>`;
  function draw(){
    const row=d.design[fit*5+t],key=Object.keys(d.exchange_field_T)[axis],scale=d.exchange_field_T[key][1];
    const threshold=row.targets['1'],sample=design[j],length=sample.rectangle_columns;
    const rounded=(x,m)=>fmt(decimal(x),unit,m,true);
    $('sweepNumbers').innerHTML=metric('Centroid above',rounded(threshold.centroid_T_above[key],4),'T')+
      metric('Work fraction above',rounded(threshold.must_exceed,5))+metric('Scale cap',rounded(scale,4),'T');
    $('workTable').innerHTML=table(['Complete rungs','Work fraction above','Centroid above (T)'],Object.entries(row.targets).map(([h,v])=>[h,v.must_exceed,v.centroid_T_above[key]]));
    $('workCaption').textContent='Use strict inequalities. The centroid is the pickup-weighted mean field for a full sweep from zero. One complete rung in a product factor rules out confinement to independent legs.';
    $('sweepScope').textContent=(fit===2?'Collinear antisymmetric exchange ≤ 0.026 meV per leg bond. ':'')+'Use the stated exchange and conversion ranges jointly. '+(t?'An isotherm starts at zero polarization. A pulsed trace needs its own heat and polarization bounds.':'Zero entropy charge. A dynamic pulse needs its own signed heat budget and the dynamic test in the CLI.');
    $('sweepFV').value=n(sample.field_T)+' T';$('sweepField').setAttribute('aria-valuetext',n(sample.field_T)+' tesla');
    scene('sweepRuler',w=>ruler(w,length));
    $('sweepResult').textContent=length?'A factor must cover '+length+(length===1?' complete rung.':' consecutive complete rungs.'):'Independent legs remain unresolved.';
    exported={kind:'design',published_work:d.measured_work,axis_calibration:key,scale_upper_T:scale,thresholds:row,
       independent_example:{...record.sweep,results:[sample]},recrossing_control:pulse,sources:d.inputs.sources};
  }
  return binder(draw,{sweepT:x=>t=Number(x),sweepModel:x=>fit=Number(x),sweepG:x=>axis=Number(x),sweepField:x=>j=Number(x)});
}


// Floors at the least favorable measured (q upper, a lower). Decisions
// are integer polynomial comparisons. The diagram itself is illustrative.
function quartetMinimum(q,a){
  if(q<0n||a<0n||6n*q>unit)return null;
  if(2n*a>q&&(2n*a-q)**2n>3n*q*(unit-q))return null;
  const above=(x,y)=>5n*x>3n*y&&32n*x**3n-4n*x*x*y-8n*x*y*y-y**3n>0n;
  if(!q||!above(a,2n*q))return {test:'unresolved',weight:'0.0000000000',branch:'Biseparable state'};
  if(above(a*a-q*q,2n*q*(2n*a-q))){
    return {test:'excluded',weight:fmt(3n*q*q+(2n*a-q)**2n,3n*q*unit,10),branch:'Singlet mixture'};
  }
  const gain=BigInt(record.root.gainUpper),root=BigInt(record.root.tUpper),d=10n**18n;
  const num=a*d-2n*q*root;
  return {test:'excluded',weight:fmt(num>0n?num:0n,unit*gain,10),branch:'Critical cut'};
}

function quartetPlane(width,q,a){
  const w=Math.max(width,242),X=t=>40+(w-53)*6*t,Y=t=>180-160*t/.5;
  const curve=Array.from({length:101},(_,j)=>j/600);
  let body='';
  for(let v of [0,.1,.2,.3,.4,.5])body+=line(40,Y(v),w-13,Y(v))+text(32,Y(v)+4,v,'end');
  for(let v of [0,.05,.10,.15])body+=text(X(v),201,v.toFixed(2));
  const T=Number(record.root.tUpper)/1e18;
  const path=curve.map(v=>X(v)+','+Y(v/2+Math.sqrt(.75*v*(1-v)))).join(' ');
  body+=`<polygon points="${path} ${X(1/6)},${Y(T/3)}" fill="#dfdfdf"/>
         <polyline points="${path}" stroke="#272727" stroke-width="1.4" fill="none"/>`;
  body+=line(X(0),Y(0),X(1/6),Y(T/3),'var(--warn)',1.7);
  if(q!==null&&a!==null){
    body+=line(X(q),Y(0),X(q),Y(a),'#5e5e5e')+line(X(0),Y(a),X(q),Y(a),'#5e5e5e');
    body+=dot(X(q),Y(a),6,'#080808')+dot(X(q),Y(a),3.6,'#ffffff');
  }
  return svg(w,213,body,'Allowed correlations. The shaded region above the straight line forces genuine four-spin entanglement.');
}

function quartet(){
  let example=true;
  view.innerHTML=title('How much four-spin entanglement is compulsory?','Bound the local state on two neighboring spin-half dimers.',label('Two correlations'))+testNav()+`<div class="layout">
   ${panel('Simultaneous bounds',`<div class="inputs">${inputBox('tripMax','Triplet mean q ≤','0.013')}${inputBox('weakMin','Bridge alignment a ≥','0.045')}</div>
    <p>The triplet mean is 0.75 plus the mean spin dot product inside the two dimers. The bridge alignment is minus the dot product across the central link.</p>
    <div class="links"><button id="quartetSample">Design example</button><button id="quartetZero">Two singlets</button><button id="clear">Clear</button></div>
    <figure id="quartetPlane" class="art"></figure>
    <p class="small">Horizontal axis q, vertical axis a. The shaded region is physically allowed and forces genuine four-spin entanglement. The straight boundary is attainable by biseparable mixtures.</p>`,'','major')}
   ${panel('Minimum required weight',`<div id="qVerdict" aria-live="polite"></div>
    <p id="qScope" class="small"></p><div class="links">${note('quartet','Proof of sharpness')}<a class="external" href="#bridges">Copper nitrate</a></div>`)}
   ${panel('Why the adverse point suffices',`<p>The test uses q between zero and 1/6 and nonnegative a. Increasing the permitted triplet population or decreasing the required bridge alignment only weakens the inference. If the corner is physical, a state attaining this minimum exists for the two local bounds.</p><p>This does not establish a consistent chain of overlapping quartets. The command-line test accepts unnormalized channels and checks additional translation constraints.</p>`)}
   ${panel('What “genuine” means',`<p>Every decomposition must contain a contribution that cannot split across any of the seven ways to divide the four spins into two groups. This refers to the four spins left after discarding the rest.</p>`)}
   </div>`;
  function draw(){
    const q=decimal($('tripMax').value.trim()),a=decimal($('weakMin').value.trim());
    const domain=q!==null&&a!==null&&q>=0n&&q*6n<=unit&&a>=0n;
    const r=domain?quartetMinimum(q,a):null,pass=r?.test==='excluded';
    $('save').disabled=!r;
    const verdict=r?(pass?'Four-spin entanglement required':'Biseparable state possible'):domain?'Incompatible with a four-spin state':'Enter 0 ≤ q ≤ 1/6 and a ≥ 0';
    $('qVerdict').innerHTML=`<p class="decision">${verdict}</p>`+(r?`<dl class="facts">${keyval('Weight ≥',r.weight)}${keyval('Attaining family',r.branch)}</dl>`:'');
    $('qScope').textContent=r?(example?'Design input. ':'User bounds. ')+(pass?'The displayed floor is rounded down.':'These bounds allow a state with no genuine four-spin weight.'):'No claim. Check the normalization, sign and uncertainty bounds.';
    scene('quartetPlane',w=>quartetPlane(w,r?Number(q)/1e9:null,r?Number(a)/1e9:null));
    exported=r?{kind:example?'design':'user inputs',triplet_mean_max:$('tripMax').value,alignment_min:$('weakMin').value,
      scope:'Two local bounds only, no chain extension asserted.',...r}:null;
  }
  const set=(q,a)=>{example=true;$('tripMax').value=q;$('weakMin').value=a;draw()};
  $('quartetSample').onclick=()=>set('0.013','0.045');
  $('quartetZero').onclick=()=>set('0','0');
  $('clear').onclick=()=>set('','');
  return binder(draw,{tripMax:()=>example=false,weakMin:()=>example=false});
}


function tags(){
  let demo=true;
  view.innerHTML=title('A second electron axis','Must the electron and the named nucleus share an entangled group?',label('Controlled echo'))+testNav()+`<div class="layout">
    ${panel('Five pulse settings',`<figure id="pulsePlot"></figure>
    <p>Prepare the same state, repeat the same local nuclear rotation 0 to 4 times, then decode. Measure the electron along the axis shown above each repeat count.</p>
    <dl class="facts">${keyval('Even contrast C','(2X₂ − X₀ − X₄) / 4')}${keyval('Odd contrast S','(Y₃ − Y₁) / 2')}</dl>
    <div class="inputs">${inputBox('tagC','Lower bound on |C|','0.57')}${inputBox('tagS','Lower bound on |S|','0.56')}${inputBox('tagLoss','Bias on combined score','0.03')}</div>
    <div class="links"><button id="tagDemo">Design example</button><button id="tagOne">Single axis</button><button id="clear">Clear</button></div>`,'','major')}
    ${panel('Required weight',`<div id="tagDecision" aria-live="polite"></div><p id="tagText" class="small"></p>
      <p>The pulse must target only the specified nucleus, within the bias budget. The decoder can involve other spins, but must be controlled by the electron in a fixed basis.</p>
      <div class="links">${note('tags','Phase filters')}<a class="external" href="#echo">See the measured scan</a></div>`)}
    ${panel('Three nuclei in one experiment',`<p>Use three fresh, independent, uniform octal digits per trial, one per nucleus. Each selects a repeat count and a phase. This example uses fixed positive orientations and zero phase offset.</p>
      ${inputBox('tagDraw','Three digits, each 0–7','257')}
      <dl class="facts" id="tagPlan"></dl><p class="small">This is a setting compiler. Each experimental shot needs independently sampled digits.</p>`,label('Design','amber'))}
    ${panel('Random sampling',`<p>With 35,000 positive signed outcomes in 40,000 independent binary trials, a 1% one-sided risk and at most 0.04 bias, the planned test would require at least <strong>${pc(record.tags.all_joined_weight_lower,2)}</strong> weight on groups containing all four named sites.</p>
    <p class="small">These are target outcomes. The archived photon counts cannot be treated as signed binary outcomes.</p>${source(agentRoot+'/blob/v'+version+'/examples/tags.json','Example contract')}`)}
   </div>`;
  function draw(){
    scene('pulsePlot',w=>{
      let z=line(.10*w,42,.90*w,42);
      for(let i=0;i<5;i++){
        const x=(i+.5)*w/5;
        z+=text(x,20,i%2?'Y':'X')+dot(x,42,7,i%2?'var(--pos)':'var(--data)')+text(x,73,i);
      }
      return svg(w,95,z,'Electron X at zero, two and four repeats. Y at one and three.');
    });
    const vals=['tagC','tagS','tagLoss'].map(k=>$(k).value.trim()),[c,s,b]=vals.map(decimal);
    const ok=[c,s,b].every(x=>x!==null&&x>=0n&&x<=unit),v=ok?c+s-2n*b-unit:0n;
    const heading=!ok?'Enter bounds from 0 to 1':v>0n?'A shared factor is required':'Sharing remains unresolved';
    $('tagDecision').innerHTML=`<p class="decision">${heading}</p>`+(ok?`<dl class="facts">${keyval('Weight ≥',fmt(v>0n?v:0n,unit,10))}${keyval('Need |S| above',fmt(unit+2n*b-c,unit,9,true))}</dl>`:'');
    $('tagText').textContent=(demo?'Illustrative settings. ':'User bounds. ')+'Use simultaneous bounds before the combined bias charge. The factor may include other spins. The reduced pair can be separable.';
    const code=$('tagDraw').value.trim();
    let plan=null;
    if(/^[0-7]{3}$/.test(code)){
      const vals=[...code].map(Number),idx=vals.reduce((t,m)=>t+[2,1,1,0,0,3,3,2][m],0)%4;
      plan={digits:code,repeats:vals.map(m=>[0,1,1,2,2,3,3,4][m]),axis:['X','-Y','-X','Y'][idx]};
    }
    $('tagPlan').innerHTML=plan?keyval('Repeats',plan.repeats.join(' · '))+keyval('Signed electron axis',plan.axis):keyval('Input','Three digits required');
    $('save').disabled=!ok;
    exported=ok?{kind:demo?'design':'user bounds',even_min:vals[0],odd_min:vals[1],score_bias:vals[2],shared_factor_required:v>0n,
      weight_lower:fmt(v>0n?v:0n,unit,10),scope:'Global factor, controlled readout and local tags.',independent_design:plan}:null;
  }
  const set=(c,s,b)=>{demo=true;$('tagC').value=c;$('tagS').value=s;$('tagLoss').value=b;draw()};
  $('tagDemo').onclick=()=>set('0.57','0.56','0.03');
  $('tagOne').onclick=()=>set('1','0','0');$('clear').onclick=()=>set('','','');
  return binder(draw,{tagC:()=>demo=false,tagS:()=>demo=false,tagLoss:()=>demo=false,tagDraw:()=>{}});
}

function nuclearSites(row,count){
  return row.slice(0,count).map((x,i)=>({x,index:ref.isotope.sites[i],
    name:['C5','C2','C6','N','C1','C3'][i]}));
}
function nuclei(){
  const d=ref.isotope,profs=Object.values(d.profiles);
  const winners=d.contact_pairs.filter(x=>x.flat_admitted===false);
  if(winners.length!==1||d.contact_pairs.length!==10||d.contact_pairs.some(x=>typeof x.flat_admitted!=='boolean')){
    throw Error('Rebuild the nitrogen contact tests');
  }
  const pair=winners[0];
  let prep=2,method=1,tilt=24,drift=0;
  view.innerHTML=title('Diamond with nitrogen','How much space must one entangled register occupy at 3.7 K?',label('Conditional on errors','amber'))+`<div class="layout">
   ${panel('Thinnest allowed placement',`<dl class="metrics compact" id="nMetrics" aria-live="polite"></dl>
     <figure id="nPlanes" class="art"></figure>
     <div class="range-label"><label for="nTilt">View from the slab edge</label><output id="nAngle" for="nTilt"></output></div>
     <input id="nTilt" type="range" min="0" max="90" value="24">
     <p id="nStatus"></p><p class="small">Carbon sites are blue. N marks the intrinsic nitrogen. The electron contributes to the state test but has no point assigned in this geometry. Tilt changes the picture only.</p>`,'<span class="tag" id="nShape"></span>','major')}
   ${panel('Change the assumptions',`${select('nPrep','Prepared register',['5 qubits · 4 nuclei','6 qubits · 5 nuclei','7 qubits · 6 nuclei'],prep)}
     ${select('nModel','Coupling limits',['113 pairs · main','113 pairs · wider rounding','120 pairs · single shifts ≤ 1 Hz','120 pairs · single shifts ≤ 0.55 Hz'],method)}
     <div class="range-label"><label for="nDrift">Motion per site</label><output id="nOffset" for="nDrift"></output></div>
     <input id="nDrift" type="range" min="0" max="100" step="1" value="0">
     <dl class="facts" id="nFacts"></dl><p class="small" id="nScope"></p>
     <div class="links">${note('isotope','Assumptions and proof')}${source(ref.sources.diamond[3],'Spin imaging')}</div>`)}
   ${panel('Two contacts change the conclusion',`<p>Keep the 108 carbon pairs under wider rounding. For the four nuclei of the five-qubit preparation, only one of ten possible two-contact choices excludes a plane. It uses nitrogen with imaging carbons <strong>${pair.contacts.join(' and ')}</strong>. The thinnest allowed slab is only about one picometre thick.</p>
     <p>For a different question, give one of those 110 readings unlimited error. The five carbon sites of the seven-qubit register still cannot share a plane. The nitrogen contacts rule out all eight flat alternatives allowed when carbon pair 9–12 was missing.</p>
     <div class="links"><a class="external" href="#diamond">Carbon-only search</a><a class="external" href="#nitrogen">Plan a repeat</a>${note('register','State and label checks')}</div>`)}
   ${panel('What is shared?',`<p>The experiment prepared each register separately. With twice the stated fidelity errors and an additional absolute 0.01 allowance, the displayed weight must involve genuine entanglement of the entire register in every pure-state mixture.</p>
     <p>Discarding the electron can erase the entanglement. The error limits require validation. Geometry and overlap must refer to the same sites.</p>
     <div class="links"><a class="external" href="#gradient">Try the field challenge</a>${source(ref.sources.diamond[0],'Overlap table')}</div>`)}
   </div>`;
  function draw(){
    const c=profs[method],r=c.registers[prep],points=c.examples[r.width.example],sites=nuclearSites(points,r.qubits-1);
    const lower=s=>{const v=decimal(s)-2n*BigInt(drift)*1000000n;return fmt(v>0n?v:0n,unit,8)};
    const width=lower(r.width.lower_nm),diam=lower(r.diameter.lower_nm),positive=n(width)>0;
    $('nMetrics').innerHTML=metric('Width ≥',width.slice(0,7),'nm')+metric('Diameter ≥',diam.slice(0,6),'nm')+
       metric('Genuine weight ≥',fmt(decimal(r.genuine_weight_lower)*100n,unit,1),'%');
    $('nShape').textContent=positive?'Plane excluded':'Width unresolved';
    $('nShape').className=positive?'tag strong':'tag amber';
    $('nOffset').value=drift+' pm';
    $('nAngle').value=tilt+'°';
    $('nFacts').innerHTML=keyval('Six-site tuples',c.distinct)+keyval('Fixed scales also work',c.fixed_scales)+
      keyval('Nonflat quartets',c.nonflat_quartets+' of 15')+keyval('Overlap floor',n(r.overlap_min).toFixed(3));
    $('nStatus').textContent='The '+(r.qubits-1)+' lattice centers need a slab at least '+r.width.lower_nm+' nm thick. '+
      (drift?'After allowing '+drift+' pm at each site, '+(positive?'the floor is '+width+' nm.':'the thickness guarantee disappears.'):'The diameter minimum can occur in another placement.');
    $('nScope').textContent=(method>1?'Seven single-projection readings require extra shift assumptions. ':'Five nitrogen pairs have readings in both electron projections. ')+
      'One picometre (pm) is 0.001 nm. Motion costs twice the radius in the length bounds. Its frequency effects must already be covered.';
    scene('nPlanes',w=>carbonDrawing(w,sites,tilt));
    exported={material:'diamond',kind:d.kind,sites,profile:c.profile,qubits:r.qubits,register:r,
      radius_pm:drift,width_nm_lower:width,diameter_nm_lower:diam,distinct:c.distinct,proof_sha256:d.proof_sha256,
      assumptions:'Twice the printed fidelity error plus 0.01. Frequency shifts from displacement covered in profile.',sources:ref.sources.diamond};
  }
  return binder(draw,{nTilt:v=>tilt=+v,nPrep:v=>prep=+v,nModel:v=>method=+v,nDrift:v=>drift=+v});
}

// Only these three contacts are varied here. They share the six-site
// projection. The original 9–N interval constrains the same physical value.
function contactFits(points,idx,l,h){
  const u=points[idx].map((x,k)=>BigInt(x-points[3][k]));
  const D=u.reduce((v,x)=>v+x*x,0n),s=u.reduce((v,x)=>v+x,0n),g=(s*s-D)**2n*unit**2n;
  if(idx===4){
    if(l<2566400000n)l=2566400000n;
    if(h>3913600000n)h=3913600000n;
  }
  return l<=h&&l*l*D**5n<=1555n**2n*g&&h*h*D**5n>=1525n**2n*g;
}
function gapDrawing(width,interval){
  const w=Math.max(width,246),x=a=>14+(w-32)*a/4,rows=ref.isotope.omit_predictions['9'];
  let z='';
  for(let i=0;i<=4;i++)z+=line(x(i),30,x(i),137)+text(x(i),157,i);
  z+=text(2,16,'Predictions with N–9 removed','start','blue');
  for(const r of rows){
    const [a,b]=r.bands[0].outer_Hz.map(Number);
    z+=line(x(a),51,x(b),51,'var(--data)',12);
  }
  z+=line(x(1),75,x(3.60),75,'var(--warn)',1.5)+text(x(2.3),70,'Gap');
  if(interval){
    const [a,b]=interval.map(v=>Number(v)/1e9);
    if(a<=4){
      z+=line(x(a),115,x(Math.min(4,b)),115,'var(--warn)',7)+dot(x(a),115,3.6,'var(--warn)');
      if(b<4)z+=dot(x(b),115,3.6,'var(--warn)');
    }
    z+=text(2,101,a>4?'Your interval exceeds this scale':b>4?'Your interval extends beyond 4 Hz':'Your N–9 limits','start');
  }else z+=text(2,115,'No new N–9 limits','start');
  return svg(w,187,z+text(w/2,181,'Ideal coupling (Hz)'),'Five predicted bands below 0.987 Hz and one at 3.617 to 3.688 Hz. The lines show outward-rounded bounds.');
}
function nitrogen(){
  const ids=['n19lo','n19hi','n18lo','n18hi','n9lo','n9hi'];
  const fields=[['1.5','1.95','1.2','1.75','',''],['1.55','1.9','1.4','1.55','',''],['','','','','3.2','3.4']];
  let sample=true;
  view.innerHTML=title('Test a measurement','Which placements survive a new nitrogen resonance measurement?',label('Diamond · 113 pairs'))+testNav()+`<div class="layout">
    ${panel('Repeat one or more contacts',`<p>Enter jointly calibrated limits in hertz on the true dipolar magnitudes. Leave both fields of any unused contact empty. The carbon numbers are imaging labels.</p>
      <div class="inputs">${join(ids.map((id,i)=>inputBox(id,'N–'+[19,18,9][Math.floor(i/2)]+(i%2?' upper':' lower')+' (Hz)',fields[0][i])))}</div>
      <div class="links"><button id="nBroad">Broad design</button><button id="nFine">Fine design</button><button id="nReject">Conflict</button><button id="clear">Clear</button></div>
      <p class="decision" id="nDecision" aria-live="polite"></p><dl class="facts" id="nOut"></dl><p class="small" id="nCase"></p>`,'','major')}
    ${panel('A gap in the predictions',`<figure id="nBands" class="art"></figure><p>Omit nitrogen–9 before searching. Five allowed bands are below 0.987 Hz. The sixth begins above 3.61685 Hz. A true interval wholly within 1–3.60 Hz would challenge the other 112 readings and their assumptions.</p>
      <p>The printed center is 3.24 Hz. The wide calibration needs at least 0.253255 Hz beyond printed errors, rounding and a 1.5% allowance.</p>${note('isotope','Withheld-pair proof')}`)}
    ${panel('What to repeat',`<p>For imaging carbons 19 and 18, the paper gives only one electron projection. Re-identify the sites and measure both projections. Include possible shifts common to both. The preset examples are proposed outcomes. None is an additional measurement.</p>
      <p>This calculator starts with the 176 allowed tuples of the wide model. It compares exact squared intervals and requires any new N–9 interval to agree with the existing one. The geometry test says nothing by itself about the state.</p>
      <div class="links"><a class="external" href="#nuclei">Inspect nuclear locations</a>${source(ref.sources.diamond[3],'Measurements')}</div>`)}
    ${panel('Inspect one survivor',`<figure id="nExample" class="art"></figure><p class="small" id="nCaption"></p>`)}
    </div>`;
  function draw(){
    const raw=ids.map(i=>$(i).value.trim()),limits=[],observations=[];
    let valid=true;
    for(let j=0;j<3;j++){
      const [a,b]=raw.slice(j*2,j*2+2);
      if(!a&&!b)continue;
      const l=decimal(a),h=decimal(b);
      if(l===null||h===null||l<0n||h<l){valid=false;break}
      limits.push([[0,1,4][j],l,h]);observations.push({carbon:[19,18,9][j],true_Hz:[a,b]});
    }
    const ok=valid&&limits.length>0;
    save.disabled=!ok;exported=null;
    $('nOut').innerHTML='';$('nExample').innerHTML='';$('nCaption').textContent='';
    scene('nBands',w=>gapDrawing(w,ok?limits.find(x=>x[0]===4)?.slice(1):null));
    if(!ok){
      $('nDecision').textContent='Enter at least one ordered pair of limits';
      $('nCase').textContent='Use nonnegative decimal numbers with up to nine decimal places.';
      $('nCaption').textContent='A complete interval is needed to select sites.';return;
    }
    const matches=[];
    record.tuples.forEach((row,i)=>{if(limits.every(args=>contactFits(row.points,...args)))matches.push(i)});
    const widths=matches.length?[0,1,2].map(j=>matches.map(i=>record.tuples[i].widths[j]).sort()[0]):null;
    $('nDecision').textContent=matches.length?matches.length+' of 176 placements survive'+(matches.length===1?'s':''):'No joint placement';
    $('nCase').textContent=(sample?'Design example. ':'User limits. ')+(matches.length?
      'Each width is minimized independently. A unique tuple still leaves the laboratory frame and other spins open.':'Audit the labels, model and calibration before making any physical claim.');
    if(matches.length){
      $('nOut').innerHTML=join(widths.map((v,j)=>keyval((j+4)+' nuclei · width ≥',v+' nm')));
      const id=matches[0];
      scene('nExample',w=>carbonDrawing(w,nuclearSites(record.tuples[id].points,6),27));
      $('nCaption').textContent='Tuple '+id+' in the wide model, with zero-based numbering. Only one allowed placement is shown.';
    }else $('nCaption').textContent='No compatible placement to draw.';
    const input={schema:'qr-isotope/1',source:sample?'Design example from the atlas':'User limits entered in the atlas',kind:'design',
      assumptions:'Joint ideal magnitude bounds assumed, including residual systematics. Validate before use as measurements.',
      normalization:'ideal-dipolar-magnitude-Hz',profile:'wide',records:observations};
    exported={input,status:matches.length?'compatible':'inconsistent',witness_indices:matches,widths_nm_lower:widths,
      proof_sha256:ref.isotope.proof_sha256};
  }
  const fill=vals=>{sample=true;ids.forEach((id,i)=>$(id).value=vals[i]||'');draw()};
  $('nBroad').onclick=()=>fill(fields[0]);$('nFine').onclick=()=>fill(fields[1]);
  $('nReject').onclick=()=>fill(fields[2]);$('clear').onclick=()=>fill([]);
  return binder(draw,Object.fromEntries(ids.map(id=>[id,()=>sample=false])));
}

function signChart(width,rows,pick){
  const w=Math.max(242,width),left=35,right=w-14;
  const x=j=>left+(right-left)*j/(rows.length-1),y=s=>183-162*(s-.49)/.36;
  let g='';
  for(const s of [.5,.6,.7,.8])g+=line(left,y(s),right,y(s))+text(left-7,y(s)+4,(100*s).toFixed(0)+'%','end');
  for(const j of [0,24,49,74])g+=text(x(j),202,((j+1)/100).toFixed(2));
  g+=line(x(pick),18,x(pick),184,'var(--faint)');
  for(const [key,col] of [['product_cap','var(--warn)'],['success_floor','var(--data)']]){
    const pts=rows.map((r,j)=>[x(j),y(n(r[key]))]);
    g+=`<polyline points="${pts.map(p=>p.join(',')).join(' ')}" stroke="${col}" stroke-width="2.2" ${key==='product_cap'?'stroke-dasharray="5 4"':''} fill="none"/>`;
    g+=dot(...pts[pick],4.3,col);
  }
  return svg(w,233,g+text(w/2,227,'Phase separation per site (rad)'),
    'The solid line shows the guaranteed success floor. The dashed line shows the independent-probe ceiling.');
}

function gradient(){
  const d=ref.gradient,g=ref.blind,best=g.geometry.quartets.find(t=>t.sites.join()===g.geometry.minimized_sites[0].join());
  let k=28,a=1,p=0;
  view.innerHTML=title('Field challenge','Could an entangled probe guess a hidden field sign more often than any independent probe?',label('Proposed experiment','amber'))+`<div class="layout">
    ${panel('One known spatial pattern',`<dl class="metrics compact" id="signNumbers" aria-live="polite"></dl>
      <figure id="signTrace" class="art"></figure>
      <div class="legendLine"><span>Five-qubit floor</span><span>Independent ceiling</span></div>
      <div class="range-label"><label for="signPhase">Phase separation</label><output id="signPhi" for="signPhase"></output></div>
      <input id="signPhase" type="range" min="1" max="75" value="29"><p id="signCall"></p>
      <p class="small">The floor uses a five-qubit target overlap of at least 0.782 at the time of sensing. This transfers a historical overlap under stated error assumptions. The graph is a forecast.</p>`,'<span class="tag" id="signTag"></span>','major')}
    ${panel('Choose an exposure',`${select('signError','Error allowances',['Ideal query','Small calibrated errors','Larger errors'],a)}
      ${select('signPattern','Known pattern',['C5, C2 vs C6, N','C5, C6 vs C2, N','C5, N vs C2, C6'],p)}
      <dl class="facts" id="signLimits"></dl>
      <p class="small">Choose the pairing first. A referee privately draws a fresh fair sign after preparation. Reverse that sign on two nuclei, refocus the electron and allow one exposure. Score every guess.</p>
      <div class="links"><button id="signReset">Use 0.29 rad</button>${note('gradient','Derivation')}</div>`)}
    ${panel('What if the pattern is also secret?',`<p>Prepare the probe before the referee draws either the sign or the pairing. Only reveal the pairing after the sensing pulse. A different input, a four-qubit Dicke state, can beat every mixture split into two or more groups even when the final readout is unrestricted.</p>
      <p>A search over all 15 choices of four nuclei favors <strong>C6, N, C1 and C3</strong> for the smallest worst-case phase slope in the wide geometry model. They require a slab at least 0.2439 nm thick under its lattice assumptions.</p>
      ${table(['Pairing','Slope cap per nm'],best.patterns.map(v=>[v.pattern,v.slope_upper_per_nm]))}
      <div class="links"><a class="external" href="#blind">Test a hidden-pattern score</a>${note('blind','Three sharp limits')}</div>`)}
    ${panel('At 0.29 rad',`<dl class="facts" id="signCount"></dl><p>Counts cover three fixed batches, a 1% family decision risk and a 5% miss budget. Independent trials and a calibrated five-qubit parity analyzer are required for this plan.</p>
      <p class="small">The two games need different preparations. Neither has an archived score. The advantage compares equal queries, with no claim about speed or simultaneous field estimation.</p>
      <a class="external" href="#nuclei">See the register geometry</a>`)}
    </div>`;
  function draw(){
    const set=d.grid[a],r=set.rows[k],plan=set.plan,cost=ref.isotope.profiles.wide.tetrahedron.patterns[p];
    const quant=x=>BigInt(x.replace('.',''));
    $('signNumbers').innerHTML=metric('Gain ≥',fmt(quant(r.guaranteed_gain),1000000000n,3),'pp')+
       metric('Probe ≥',fmt(quant(r.success_floor),1000000000n,2),'%')+metric('Product ≤',fmt(quant(r.product_cap),1000000000n,2,true),'%');
    $('signTag').textContent=r.advantage?'Advantage':'Open';
    $('signTag').className=r.advantage?'tag strong':'tag amber';
    $('signPhi').value=((k+1)/100).toFixed(2)+' rad';
    $('signCall').textContent=r.advantage?'The lower bound clears the best independent strategy. Gain is in percentage points (pp).':
      'These bounds leave the independent strategy competitive. No advantage is guaranteed here.';
    scene('signTrace',w=>signChart(w,set.rows,k));
    $('signLimits').innerHTML=keyval('Separation error',n(r.separation_error_rad)+' rad')+
       keyval('Net offset cap',n(r.offset_cap_rad)+' rad')+keyval('Channel distance',n(r.channel_distance))+
       keyval('Readout bias',n(r.readout_bias))+keyval('Wide slope cap',cost.gradient_upper_per_nm+' / nm');
    $('signCount').innerHTML=keyval('Per pattern',plan.shots_each?plan.shots_each.toLocaleString('en-US'):'No guarantee')+
       keyval('Total trials',plan.shots_each?plan.shots_total.toLocaleString('en-US'):dash);
    exported={kind:d.kind,pattern:d.patterns[p],sites:d.sites,exposure:r,wide_slope:cost,plan_at_029_rad:plan,
      conditional_on:'Five-qubit overlap at exposure, stated phase model and one simultaneous query.'};
  }
  $('signReset').onclick=()=>{k=28;$('signPhase').value='29';draw()};
  return binder(draw,{signPhase:v=>k=+v-1,signError:v=>a=+v,signPattern:v=>p=+v});
}

// Exact first-quadrant score comparisons. This view fixes tan(theta/2)
// and risk, but recalculates the penalty and channel correction per entry.
function integerRoot(x){
  if(x<2n)return x;
  let u=1n<<BigInt(Math.ceil(x.toString(2).length/2));
  for(;;){const v=(u+x/u)/2n;if(v>=u)return u;u=v}
}
function blindScore(wins,count,tau){
  const constants=record.blind_constants;
  const [r,s]=constants.radius_squared.map(BigInt),T=1000000000000n,H=10n**22n;
  const D=BigInt(constants.scale),[prod,b,q]=constants.overlaps.map(BigInt);
  const v=r*T*T,den=s*count,x=integerRoot(v/den);
  const penalty=x*x*den<v?x+1n:x;
  const M=T*count;
  const z=w=>(2n*w-count)*T-(penalty+2000n*tau)*count;
  const higher=(w,t)=>z(w)>0n&&(z(w)*D)**2n>M*M*(D*D-t*t);
  function first(t){
    if(!higher(count,t))return null;
    let lo=0n,hi=count;
    while(hi-lo>1n){
      const m=(hi+lo)/2n;
      if(higher(m,t))hi=m;else lo=m;
    }
    return Number(hi);
  }
  const conflict=higher(wins,q),pass=higher(wins,b),lower=2n*wins*T-penalty*count;
  const starts=first(b),stops=first(q);
  let weight='0.0000000000';
  if(pass&&!conflict){
    const rad=a=>integerRoot((D*D-a*a)*H*H/(D*D));
    const fb=rad(b),ub=fb*fb*D*D<(D*D-b*b)*H*H?fb+1n:fb;
    const t=z(wins);
    weight=fmt(((t*D)**2n+(b*b-D*D)*M*M)*(rad(q)+fb),M*(t*H+ub*M)*(b*b-q*q),10);
  }
  return {mean_lower:fmt(lower<0n?0n:lower,2n*M,12),joined_weight_lower:conflict?null:weight,
    status:conflict?'inconsistent':pass?'four joined':higher(wins,prod)?'beats product':'unresolved',
    wins_to_exclude_biseparable:starts===stops?null:starts,wins_inconsistent_from:stops};
}
function blindChart(width,status,tau){
  const w=Math.max(245,width),d=ref.blind.ideal,x=a=>10+(w-20)*(a-.5)/.5;
  let g='';
  for(const p of [.5,.6,.7,.8,.9,1])g+=line(x(p),24,x(p),207)+text(x(p),225,(100*p).toFixed(0)+'%',p===1?'end':p===.5?'start':'middle');
  const rows=[['Four separate inputs',n(d.product_cap)+tau],['Any split across sites',n(d.biseparable_cap)+tau],
    ['Any input',n(d.all_probes_cap)+tau],['Lower score bound',n(status.mean_lower)]];
  rows.forEach(([name,v],j)=>{
    const y=17+j*51,a=Math.min(v,1),end=x(Math.max(.5,a)),col=j===3?'var(--data)':'var(--warn)';
    g+=text(10,y,name,'start')+text(w-8,y,(100*a).toFixed(2)+'%','end');
    g+=line(10,y+15,end,y+15,col,4)+dot(end,y+15,4,col);
  });
  return svg(w,232,g,'Corrected score ceilings on separate, split and unrestricted probes against the statistical lower bound. Bars start at one half.');
}
function blind(){
  const d=ref.blind,ids=['blindCount','blindWins','blindLeak'];
  let sample=true;
  view.innerHTML=title('Test a measurement','Withhold the pattern until after the pulse. Can the four sites still be split?',label('Design · 1% risk'))+testNav()+`<div class="layout">
    ${panel('Hidden-pattern sign score',`<div class="inputs">${inputBox('blindCount','Fixed trials','800000')}${inputBox('blindWins','Correct signs','618400')}${inputBox('blindLeak','Channel distance cap','0.001')}</div>
       <div class="links"><button id="blindGood">Design score</button><button id="blindOpen">Lower score</button><button id="blindFail">Conflict</button><button id="clear">Clear</button></div>
       <p id="blindCall" class="decision" aria-live="polite"></p>
       <dl id="blindResult" class="facts"></dl><p class="small" id="blindWhy"></p>`,'','major')}
    ${panel('Three physical ceilings',`<figure class="art" id="blindBars"></figure>
       <p class="small">The bars start at chance. The gray bars include channel error in each ceiling. Black gives the lower confidence bound. Displayed percentages are approximate. Decisions use integer comparisons.</p>`)}
    ${panel('How to play',`<p>Prepare C6, N, C1 and C3 before a referee draws a fresh uniform pairing and an independent fair sign. Expose all four once. Reveal the pairing, commit the guess, then reveal the sign. Pool all trials, including failures. Knowing the pairing too early would allow a three-site state to fake the result.</p>
       <p>Fix the full separation to twice arctan(3/11), about 0.5325 rad. The test allows any joint readout and demands a trace-distance cap on each realized channel, including leaks to memories. It assumes independent trials and a trusted scorer.</p>
       <div class="links">${note('blind','Protocol and proof')}<a class="external" href="#gradient">What if the pattern is known?</a></div>`)}
    ${panel('An attainable target',`<p>A Dicke state, a coherent combination of the six ways to excite two of four spins, can reach about 78.02% in the ideal game with a sequence of local measurements.</p>
       <p>The hidden-pattern score has not been measured here. The diamond locations come from separate spectroscopy. No spatial length follows from the score alone.</p>
       <a class="external" href="#nuclei">Explore the nuclear positions</a>`)}
    </div>`;
  function draw(){
    const values=ids.map(id=>$(id).value.trim()),[count,wins,tau]=values;
    const cost=decimal(tau);
    $('blindResult').innerHTML='';$('blindBars').innerHTML='';
    if(![count,wins].every(t=>/^\d{1,15}$/.test(t))||BigInt(count)<1n||BigInt(wins)>BigInt(count)||cost===null||cost<0n||cost>unit){
      $('blindCall').textContent='Check the counts and channel limit';
      $('blindWhy').textContent='Use nonnegative integer counts with at least one trial. The channel limit must be between zero and one, with at most nine decimal places.';
      exported=null;save.disabled=true;return;
    }
    save.disabled=false;
    const r=blindScore(BigInt(wins),BigInt(count),cost);
    const meaning={'four joined':'One factor must join all four sites','beats product':'Independent inputs ruled out','inconsistent':'Check the exposure and score','unresolved':'No exclusion'};
    const grouped=r.status==='four joined',lo=r.wins_to_exclude_biseparable,hi=r.wins_inconsistent_from;
    $('blindCall').textContent=meaning[r.status];
    $('blindResult').innerHTML=keyval('Lower score bound',r.mean_lower)+
       keyval('Wins requiring all four',lo===null?'No feasible count':lo.toLocaleString('en-US')+'–'+(hi===null?Number(count):hi-1).toLocaleString('en-US'))+
       (grouped?keyval('Mean joined weight ≥',fmt(BigInt(r.joined_weight_lower.replace('.','')),100000000n,3)+'%'):'');
    $('blindWhy').textContent=(sample?'Hypothetical score. ':'Entered score. ')+(r.status==='inconsistent'?
       'Even an unrestricted probe cannot account for this lower limit under the assumptions. No factor claim follows.':grouped?
       'A factor joining the four nuclei can include other systems. Even a classical label at readout can change what follows for the reduced state.':
       'Mixtures with changing splits remain unexcluded. This gives no proof of separability.');
    scene('blindBars',w=>blindChart(w,r,Number(cost)/1e9));
    const input={schema:'qr-blind/1',kind:'design',source:sample?'Atlas design score':'User-entered atlas sensitivity',
      assumptions:'Uniform independent pattern and sign after preparation. One query, late pattern disclosure, fixed independent trials, uniform channel bound. Validate before experimental use.',
      normalization:'one-exposure-late-pattern',sites:d.sites,tan_half_phase:'3/11',channel_distance:tau,risk:'0.01',trials:Number(count),correct:Number(wins)};
    exported={input,...r};
  }
  const set=(a,b,c)=>{sample=true;ids.forEach((id,i)=>$(id).value=[a,b,c][i]);draw()};
  $('blindGood').onclick=()=>set('800000','618400','0.001');$('blindOpen').onclick=()=>set('800000','600000','0.001');
  $('blindFail').onclick=()=>set('800000','660000','0.001');$('clear').onclick=()=>set('','','');
  return binder(draw,Object.fromEntries(ids.map(id=>[id,()=>sample=false])));
}

// Lower and upper limits in these panels are directional, including at
// display precision. Keep the integer comparisons separate from graphics.
function shortBound(value,places=3,upper=false){
  const [whole,rest='']=String(value).split('.');
  return fmt(BigInt(whole+rest),10n**BigInt(rest.length),places,upper);
}
function geSquare(cx,cy,r,mode){
  const pts=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([x,y])=>[cx+r*x,cy+r*y]);
  let g='';
  for(const [i,j,k] of [[0,2,'diagonal'],[1,3,'diagonal'],[0,1,'horizontal'],[2,3,'horizontal'],[1,2,'vertical'],[3,0,'vertical']]){
    const [x1,y1]=pts[i],[x2,y2]=pts[j],diagonal=k==='diagonal';
    const hi=mode==='sides'?!diagonal:mode==='diagonal'?diagonal:mode===k;
    const ink=hi?'var(--data)':mode==='open'?'var(--muted)':'var(--warn)';
    g+=`<path d="M${x1} ${y1}L${x2} ${y2}" stroke="${ink}" stroke-width="${hi?4:1.6}" ${hi?'':'stroke-dasharray="4 5"'}/>`;
  }
  pts.forEach(([x,y],i)=>g+=dot(x,y,12,'var(--control)')+dot(x,y,11,'var(--surface)')+text(x,y+4,i+1,'middle','blue'));
  return g;
}
function geDiagram(width,row){
  const w=Math.max(250,Math.floor(width)),wide=w>475,xx=wide?Math.min(128,w*.18):w/2;
  const a=wide?2*xx+12:9,b=w-12,t=wide?22:184;
  const strong=row.status==='sides stronger';
  let g=geSquare(xx,wide?88:80,wide?59:54,strong?'sides':'open');
  for(const [i,name,key] of [[0,'Horizontal','horizontal_lower_each'],[1,'Vertical','vertical_lower_each'],[2,'Diagonals','diagonal_upper_each']]){
    const y=t+i*53,end=a+(b-a)*n(row[key]),ceiling=i===2;
    g+=text(a,y,name,'start')+text(b,y,(ceiling?'≤ ':'≥ ')+shortBound(row[key],4,ceiling),'end');
    g+=line(a,y+15,b,y+15,'var(--rule)',4)+line(ceiling?a:end,y+15,ceiling?end:b,y+15,ceiling?'var(--warn)':'var(--data)',4)+dot(end,y+15,4.7,ceiling?'var(--warn)':'var(--data)');
  }
  g+=text(a,t+148,0,'start')+text((a+b)/2,t+148,'Concurrence')+text(b,t+148,1,'end');
  return svg(w,t+158,g,'Sites 1 to 4 clockwise. The side intervals use the lower bounds. The diagonal interval uses the upper bound. '+(strong?'All sides beat both diagonals.':'Their order is open.'));
}
function germanium(){
  const m=ref.germanium,r=ref.pair_order;
  let init=0,error=4;
  view.innerHTML=title('Germanium','Can two measurements rank all six pairs in a square of spin qubits?',label('Printed means · conditional','amber'))+`<div class="layout">
    ${panel('Which pairs are stronger?',`<dl class="metrics" id="geRead" aria-live="polite"></dl>
      <figure class="art" id="geBounds"></figure><p class="decision" id="geDecision"></p>
      <p id="geMeaning"></p><p class="small">Concurrence measures the entanglement left in two spins after discarding the other two. The intervals run from 0 to 1. Each applies to both pairs of that type. The diagram highlights a forced ordering in blue.</p>`,label('Individual pairs'),'major')}
    ${panel('Experimental assumptions',`${select('geInit','Starting dimers',['Horizontal','Vertical'],init)}
      <div class="range-label"><label for="geErr">Error per mean</label><output id="geValue" for="geErr"></output></div>
      <input id="geErr" type="range" min="0" max="30" step="1" value="4">
      <dl class="facts" id="geInput"></dl>
      <p class="small">The error in percentage points (pp) must cover statistics, rounding, pair labels and transfer to a common input. The published means alone do not establish these limits.</p>
      <div class="links"><a class="external" href="#order">Test new probabilities</a>${note('order','Sharp bound')}</div>`)}
    ${panel('What four spins must share',`<div id="geRanks"></div>
      <p>Each row is a separate lower bound on the share of every pure-state decomposition with the named property. Even the split can vary between components. Rank counts the number of independent terms required across a cut.</p>
      <p class="small">The last row requires rank four on both matching cuts and at least three on the diagonal cut, in the same components. The three minima need not describe one decomposition.</p>
      <div class="links"><a class="external" href="#cycle">Test a longer cycle</a>${note('cover','Two-covering proof')}</div>`)}
    ${panel('If the inputs differ',`<p id="geDrift"></p><p>Two mixtures of split states fit 0.78 and 0.66 separately. A common input must be established independently. The distance test also assumes consistent measurement axes.</p>${note('valence','Construction and drift')}`)}
    ${panel('What changes after a pulse?',`<p id="gePulse"></p><dl class="facts" id="geExport"></dl>
      <p class="small">Choose a setting fairly, keep one random pair from it, align it locally, randomize its common spin orientation and forget the labels. This defines an output even if the settings see different inputs. No such output was physically collected here.</p>
      <div class="links"><a class="external" href="#routing">Try the proposed diagonal test</a>${note('routing','Output protocol')}</div>`)}
    ${panel('Where the numbers came from',`<p>Wang and colleagues reported joint singlet readouts after roughly 140 ns ramps on four Ge/SiGe hole spins at 1 mT. A separate preparation used an exchange pulse on sites 2 and 3.</p>
      <p>The vertical indices in the S7 prose overlap. We use 23 and 14 following the S9 caption and Methods. Confirm that assignment before drawing an experimental conclusion. We used printed summaries, without the underlying shots.</p>
      <div class="links">${source(ref.sources.germanium[0],'Article')}${source(ref.sources.germanium[1],'Supplement')}${note('valence','Assumptions')}</div>`)}
    </div>`;
  function draw(){
    const prep=m.source.preparations[init],v=m.grid[error][prep.id],o=r.inputs[prep.id],before=o.grid[error],strict=before.status==='sides stronger';
    const err=(error/2).toFixed(1),span=(Number(o.debit_boundary.sufficient)*100).toFixed(3);
    const [h,y]=prep.values,sep=v.separate,align=v.aligned;
    $('geValue').value=err+' pp';
    $('geErr').setAttribute('aria-valuetext',err+' percentage points per mean');
    $('geInput').innerHTML=keyval('Horizontal mean',h)+keyval('Vertical mean',y)+
      keyval('Corrected floors',n(before.horizontal_floor).toFixed(3)+' · '+n(before.vertical_floor).toFixed(3))+keyval('Order lost near',span+' pp');
    $('geRead').innerHTML=metric('All sides ≥',shortBound(n(before.vertical_lower_each)<n(before.horizontal_lower_each)?before.vertical_lower_each:before.horizontal_lower_each,3))+metric('Each diagonal ≤',shortBound(before.diagonal_upper_each,4,true))+
      metric('Gap ≥',strict?shortBound(before.advantage_lower,4):dash);
    $('geDecision').textContent=strict?'Every side beats both diagonals':'The measurements allow a tie or a reversal';
    $('geMeaning').textContent=strict?'The diagonal pairs were never tested directly. Even the most entangled diagonals compatible with both floors fall short of the weakest side.':'Some four-spin states meet both lower limits while at least one diagonal matches or beats a side. The actual order is unknown.';
    scene('geBounds',w=>geDiagram(w,before));
    const names=['All four joined','Rank ≥ 3 on all pair cuts','Full on rows and columns, third ≥ 3'];
    $('geRanks').innerHTML=table(['Required in one component','Weight ≥'],v.profiles.map((p,i)=>[names[i],fmt(BigInt(p.weight_lower.replace('.','')),10000000000n,2)+'%']));
    $('geDrift').textContent='With the selected error, two split preparations would need trace distance of at least '+shortBound(v.mismatch.minimum_distance[0],4)+' on a scale from 0 to 1.';
    $('gePulse').textContent=sep.status==='decrease'?'The ramp would export more entanglement than the pulse program even if readout settings select different ensembles. The decrease in concurrence is at least '+shortBound(sep.decrease_lower,4)+'.':'The separate-ensemble intervals overlap. The comparison no longer forces a decrease.';
    $('geExport').innerHTML=keyval('Ramp output ≥',shortBound(sep.before.concurrence[0],3))+keyval('Pulse output ≤',shortBound(sep.after.concurrence[1],3,true))+
      keyval('Decrease with common axes and state ≥',align.status==='decrease'?shortBound(align.decrease_lower,4):dash);
    exported={material:'Ge/SiGe square',kind:m.kind,preparation:prep,exchange:m.source.preparations[2],error_per_mean:m.grid[error].error,
      pairs:before,threshold:o.debit_boundary,profiles:v.profiles,comparisons:v,caveat:m.source.combination_caveat,labels:m.source.label_caveat,
      assumptions:'Side ordering and rank need two joint projections on one four-qubit ensemble. Other statements use the separate models indicated.',sources:m.source.sources};
  }
  return binder(draw,{geInit:v=>init=+v,geErr:v=>error=+v});
}

function routing(){
  const d=ref.diagonal,keys=['horizontal','vertical','diagonal'];
  let j=28;
  view.innerHTML=title('A third measurement','Which choice of pairs could supply entanglement after an exchange pulse?',label('Proposed experiment','amber'))+`<div class="layout">
    ${panel('Output after a random choice of edge',`<p id="rtCall" class="decision" aria-live="polite"></p>
       <div id="rtTable"></div><p id="rtWhy"></p><p class="small">A zero proves separability of this randomized output. Individual pairs could still be entangled. Each positive lower limit also applies to both original pairs in that row.</p>`,label('Concurrence'),'major')}
    ${panel('Proposed joint readout',`<div class="range-label"><label for="rtFloor">Diagonal floor after pulse</label><output id="rtValue" for="rtFloor"></output></div>
      <input type="range" min="0" max="50" value="28" step="1" id="rtFloor">
      <div class="seg"><button id="rtNone">Unknown</button><button id="rtOK">0.56</button><button id="rtBad">0.88</button></div>
      <p class="small">All side probabilities have ±0.05 total error. The diagonal floor is a proposed corrected result. The first preparation needs no diagonal readout.</p><dl class="facts">${keyval('Ramp side means','0.78 · 0.66')}${keyval('Pulse side means','0.13 · 0.21')}</dl>`)}
    ${panel('One output per copy',`<p>Choose an orientation, retain a random pair in it, rotate the two spins together at random and discard the pair label. One common four-qubit input per program and consistent measurement axes are required.</p>
      <p>This calculation checks every probability interval against the triangle formed by the square roots of the three joint probabilities. Its total squared length cannot exceed 1.5. Even an extremely high measured floor can fail this check.</p>
      <div class="links">${note('routing','Construction and proof')}<a href="#order" class="external">Compare the original pairs</a></div>`)}
    ${panel('One way to measure it',`<p>Apply a calibrated exchange of sites 2 and 3 before a horizontal assay. Verify the entire operation against independent control states. Reusing a preparation pulse to define the readout can fake the effect.</p>
      <div class="links">${source(ref.sources.germanium[0],'Side measurements')}${note('valence','Calibration requirements')}</div>`)}
    </div>`;
  function draw(){
    const a=d.grid[j],b=a.result,valid=a.status!=='inconsistent';
    const out=v=>v.verdict==='separable'?'0':shortBound(v.exported_lower)+' – '+shortBound(v.exported_upper,3,true);
    const names=['Horizontal','Vertical','Diagonal'];
    $('rtFloor').value=j;
    $('rtValue').value=n(a.diagonal_lower).toFixed(2);
    $('rtFloor').setAttribute('aria-valuetext',n(a.diagonal_lower).toFixed(2));
    $('rtTable').innerHTML=table(['Pairing','Ramp','Pulse'],keys.map((k,i)=>[names[i],out(d.first.edges[k]),valid?out(b.edges[k]):dash]));
    $('rtCall').textContent=!valid?'These intervals cannot come from one pulse state':a.status==='unresolved'?'The change is unresolved':'Entangled outputs switch from sides to diagonals';
    $('rtWhy').textContent=!valid?'Check pulse timing, qubit assignment and the joint calibration. No pulse result follows from conflicting inputs.':a.status==='unresolved'?'A compatible floor strictly above one half would establish both an entangled diagonal output and separable side outputs after the pulse.':'The table describes what this hypothetical measurement would certify. The published side means alone leave the diagonal result open.';
    exported={kind:d.kind,before:d.first,after:b,status:a.status,after_diagonal_min:a.diagonal_lower,side_error:d.error,
      sources:ref.germanium.source,assumptions:'Aligned axes and one common state per preparation. Concurrence after twirling and a fair choice of edge.'};
  }
  for(const [id,k] of [['rtNone',0],['rtOK',28],['rtBad',44]])$(id).onclick=()=>{j=k;draw()};
  return binder(draw,{rtFloor:v=>j=+v});
}

// Integer arithmetic. An entered probability is an integer divided by
// 10^9. Radical upper bounds carry 36 decimal places until display.
const highUnit=10n**36n;
const upperRoot=x=>{const a=integerRoot(x);return a*a===x?a:a+1n};
function twoFloors(p,q,d,scale=unit){
  const x=p>q?p:q,y=p>q?q:p;
  const b=d*d-1n,r=d*d*y-x-b*(scale-x);
  return 2n*d*x<=(d+1n)*scale||r<=0n||r*r<=4n*b*x*(scale-x);
}
function originalCap(a,b){
  const u=highUnit,p=(a>b?a:b)*(u/unit),q=(a>b?b:a)*(u/unit);
  if(4n*p<=u)return u;
  const k=12n*q-2n*p-u;
  if(k<0n||k*k<12n*p*(u-p)){
    const z=u/2n-p+upperRoot(3n*p*(u-p));
    return z<0n?0n:z;
  }
  const e=6n*u-8n*(p+q-upperRoot(p*q));
  if(e<0n)throw Error('Incompatible projections');
  const r=upperRoot(p*u)+upperRoot(q*u)+upperRoot(e*u);
  const z=(2n*r*r+9n*u-1n)/(9n*u)-u;
  return z<0n?0n:z>u?u:z;
}
function orderVerdict(h,v,z){
  if(!twoFloors(h,v,2n))return {status:'inconsistent'};
  const p=h>v?h:v,q=h>v?v:h,a=3n*p+4n*q-2n*unit;
  const initial=2n*q>unit&&a>0n&&a*a>16n*p*q,later=4n*z>3n*unit;
  const s=x=>(2n*x>unit?2n*x-unit:0n)*(highUnit/unit),d=originalCap(p,q),w=originalCap(z,0n);
  const ub=x=>fmt(x,highUnit,12,true).replace('−','-'),lb=x=>fmt(x,highUnit,12).replace('−','-');
  return {status:initial&&later?'strict reversal':'unresolved',sides_before:initial,diagonals_after:later,
    initial_horizontal_min:lb(s(h)),initial_vertical_min:lb(s(v)),initial_diagonal_max:ub(d),
    later_diagonal_min:lb(s(z)),later_side_max:ub(w),initial_margin_lower:lb(s(q)-d),later_margin_lower:lb(s(z)-w),
    diagonal_change_lower_each:lb(s(z)-d),horizontal_change_upper_each:ub(w-s(h)),vertical_change_upper_each:ub(w-s(v))};
}
function orderDiagram(width,v){
  const w=Math.max(246,Math.floor(width)),r=Math.floor(Math.min(54,(w-80)/5)),cx=w/4;
  const one=(mid,label,strong,choice)=>geSquare(mid,r+49,r,strong?choice:'open')+text(mid,16,label)+text(mid,2*r+94,strong?(choice==='sides'?'Sides lead':'Diagonals lead'):'Order open','middle',strong?'blue':'');
  return svg(w,2*r+106,one(cx,'Initial',v.sides_before,'sides')+one(3*cx,'Later',v.diagonals_after,'diagonal')+line(2*cx,16,2*cx,2*r+94),
    'Solid lines show a guaranteed ordering on the original pairs. Initial '+(v.sides_before?'sides lead':'order unresolved')+'. Later '+(v.diagonals_after?'diagonals lead':'order unresolved')+'.');
}
const chanceInput=raw=>{const v=decimal(raw);return v===null||v<0n||v>unit?null:v};
function orderView(){
  const ids=['ordH','ordV','ordZ'];
  let demo=true;
  view.innerHTML=title('Test a measurement','Do all four sides and both diagonals exchange places in the pair ranking?',label('Four spins'))+testNav()+`<div class="layout">
    ${panel('Three joint probability floors',`<div class="inputs">${inputBox('ordH','Initial · 12 and 34','0.75')}${inputBox('ordV','Initial · 23 and 14','0.63')}${inputBox('ordZ','Later · 13 and 24','0.77')}</div>
      <div class="links"><button id="ordPlan">Proposed run</button><button id="ordTie">Equality case</button><button id="ordBad">Conflict</button><button id="clear">Clear</button></div>
      <p class="decision" id="ordCall" aria-live="polite"></p>
      <div id="ordTable"></div><p class="small" id="ordWhy"></p>`,'','major')}
    ${panel('Six individual pair states',`<figure id="ordDiagram" class="art"></figure>
      <p>Solid lines mark a set of pairs whose weakest member must beat every dashed pair. An open order leaves ties or other rankings possible.</p>
      <p class="small">The figures compare the original two-spin concurrences, on a scale from zero to one. They do not use a random choice of pair.</p>`)}
    ${panel('What to enter',`<p>Number the sites clockwise starting at the top left. Each number must lower-bound the probability that both pairs in one matching pass their maximally entangled state tests on the same trial. Never multiply separate marginal probabilities.</p>
      <p>Charge statistical uncertainty, imperfect effects, losses and drift before entry. The first two tests must see a common four-qubit state. No alignment of the different analyzers is assumed. The third test concerns a new preparation.</p>
      <div class="links">${note('order','Bound and attaining states')}<a href="#germanium" class="external">Germanium source</a><a href="#shots" class="external">Design the run</a></div>`)}
    ${panel('Why three readings suffice',`<p>A high joint probability puts a floor on the entanglement in each tested pair. It also caps what can remain in the other pairings. The first two settings tighten that cap together.</p><p>The later reading must strictly exceed 0.75 for the diagonals to lead every side. The example is a proposal. No diagonal measurement is claimed.</p>`)}
    </div>`;
  function draw(){
    const raw=ids.map(id=>$(id).value.trim()),a=raw.map(chanceInput);
    $('ordTable').innerHTML='';$('ordDiagram').innerHTML='';
    if(a.includes(null)){
      $('ordCall').textContent='Enter three lower bounds between 0 and 1';
      $('ordWhy').textContent='Use up to nine decimal places. Zero means no constraint on that probability.';
      exported=null;save.disabled=true;return;
    }
    save.disabled=false;
    const v=orderVerdict(...a);
    const event=reported_lower=>({reported_lower,false_positive_cap:'0',additional_debit:'0'});
    const input={schema:'qr-order/1',kind:'design',sites:['1','2','3','4'],normalization:'joint-two-maximally-entangled-pairs',
      source:demo?'Atlas illustration with hypothetical later preparation':'User-provided sensitivity in the atlas',
      assumptions:'Calibrated joint projections. One initial four-qubit state across both settings, separate later program. Floors after all corrections.',
      before_horizontal:event(raw[0]),before_vertical:event(raw[1]),after_diagonal:event(raw[2])};
    exported={input,...v};
    if(v.status==='inconsistent'){
      $('ordCall').textContent='The first two floors are incompatible';
      $('ordWhy').textContent='Even a fully entangled state cannot meet these constraints. Check sampling, the common input and calibration. No order follows.';
      return;
    }
    const ge=x=>'≥ '+shortBound(x,4),le=x=>'≤ '+shortBound(x,4,true);
    $('ordCall').textContent=v.status==='strict reversal'?'Every side leads first. Both diagonals lead later.':'A full reversal is unresolved';
    $('ordTable').innerHTML=table(['Each pair','Initial','Later'],[
      ['Horizontal',ge(v.initial_horizontal_min),le(v.later_side_max)],['Vertical',ge(v.initial_vertical_min),le(v.later_side_max)],
      ['Diagonal',le(v.initial_diagonal_max),ge(v.later_diagonal_min)]]);
    $('ordWhy').textContent=(demo?'Illustrative inputs. ':'Entered limits. ')+(n(v.diagonal_change_lower_each)>0?'Each diagonal must gain at least '+shortBound(v.diagonal_change_lower_each,5)+' concurrence. ':'No increase is guaranteed on both diagonals. ')+
      (v.status==='strict reversal'?'A change in rank alone does not imply that every side lost entanglement.':'An unresolved result leaves more than one order possible or permits a tie.');
    scene('ordDiagram',w=>orderDiagram(w,v));
  }
  const set=values=>{demo=true;ids.forEach((id,i)=>$(id).value=values[i]);draw()};
  $('ordPlan').onclick=()=>set(['.75','.63','.77']);$('ordTie').onclick=()=>set(['.75','.63','.75']);
  $('ordBad').onclick=()=>set(['.82','.8','.9']);$('clear').onclick=()=>set(['','','']);
  return binder(draw,Object.fromEntries(ids.map(id=>[id,()=>demo=false])));
}

// The search only proposes directions. Each lower bound uses both
// support ceilings rounded upward with integer square roots.
function cycleEstimate(first,second,pairs){
  const H=highUnit,d=2n**BigInt(pairs-1),x=first>second?first:second,y=first>second?second:first;
  if(!twoFloors(x,y,d))return {status:'inconsistent',profiles:[]};
  function support(a,t){
    return 4n*H+a*t+upperRoot((4n*H-a*t)**2n+64n*(H/(d*d))*t);
  }
  function one(a){
    const evalAt=t=>{
      const h=support(a,t),q=support(4n,t),v=8n*(x*H+y*t)-unit*h;
      if(v<=0n)return 0n;
      if(q<=h||v>unit*(q-h))throw Error('Inconsistent witness');
      return v*H/(unit*(q-h));
    };
    const base=evalAt(H);
    let best=base,at=H;
    const tryAt=t=>{
      const score=evalAt(t);
      if(score>best){best=score;at=t}
      return score;
    };
    // A uniform scan in the fourth root of t retains near-axis directions.
    const scale=100n**4n;
    for(let j=1n;j<100n;j++)tryAt(j**4n*H/scale);
    if(best>0n&&at<H){
      let low=0n,high=H;
      for(let j=0;j<87;j++){
        const a=(2n*low+high)/3n,b=(low+2n*high)/3n;
        if(tryAt(a)<tryAt(b))low=a;else high=b;
      }
    }
    return {profile:Number(a),sum_cap:fmt(support(a,H),8n*H,12,true),
      equal_weight_lower:fmt(base,H,12),weight_lower:fmt(best,H,12),
      excluded:best>0n,direction_numerator:String(at),direction_denominator:String(H)};
  }
  const profiles=(pairs===2?[1n,2n,3n]:[1n]).map(one);
  return {status:profiles[0].excluded?'excluded':'unresolved',profiles,larger_first:first>=second,
          quantum_sum_cap:fmt(d+1n,d,12,true)};
}
function cycleDiagram(width,pairs){
  const w=Math.max(246,Math.floor(width)),r=Math.min(91,(w-35)/2),h=2*r+40;
  let g='';
  const pts=Array.from({length:2*pairs},(_,j)=>{
    const a=Math.PI*(j+.5)/pairs-Math.PI/2;
    return [w/2+r*Math.sin(a),r+20-r*Math.cos(a)];
  });
  pts.forEach(([x,y],i)=>{
    const [a,b]=pts[(i+1)%pts.length];
    g+=`<path d="M${x} ${y}L${a} ${b}" stroke="${i%2?'var(--warn)':'var(--data)'}" stroke-width="3" ${i%2?'stroke-dasharray="6 4"':''}/>`;
  });
  pts.forEach(([x,y],i)=>g+=dot(x,y,12,'var(--control)')+dot(x,y,11,'var(--surface)')+text(x,y+4,i+1,'middle','blue'));
  return svg(w,h,g,'One cycle of '+2*pairs+' sites. The first test pairs odd labels with the next site. The second pairs even labels with the next, including the last with site 1.');
}
function cycleView(){
  const ids=['cyFirst','cySecond'];
  let index=0,demo=true;
  view.innerHTML=title('Test a measurement','Can two ways of pairing a ring force all the spins to belong together?',label('4 to 16 qubits'))+testNav()+`<div class="layout">
    ${panel('Two all-pair probabilities',`<div class="inputs">${select('cyPairs','Sites on one cycle',ref.germanium.cycles.map(c=>c.sites+' spins'),0)}
      ${inputBox('cyFirst','First floor','0.76')}${inputBox('cySecond','Second floor','0.64')}</div>
      <div class="links"><button id="cyGe">Ge example</button><button id="cyRing">Eight spins</button><button id="cySkew">Unequal inputs</button><button id="cyFail">Conflict</button><button id="clear">Clear</button></div>
      <p class="decision" id="cyCall" aria-live="polite"></p>
      <div id="cyTable"></div><p class="small" id="cyWhy"></p>`,'','major')}
    ${panel('One alternating cycle',`<figure id="cyDiagram"></figure>
      <div class="legendLine"><span>First pairing</span><span>Second pairing</span></div>
      <dl id="cyBounds" class="facts"></dl>
      <p class="small">Each setting tests all pairs in one matching together. The same qubit appears once in each setting.</p>`)}
    ${panel('How to read the result',`<p>Each weight is the minimum share we can guarantee in every pure-state decomposition. The split can vary from term to term. Any unmeasured spins have already been discarded.</p>
      <p>For four spins, the middle row demands rank at least three on all three pair cuts at once. The last requires full rank on the two matching cuts and at least three on the remaining cut. Each row stands on its own.</p>
      <div class="links">${note('cover','Theorem and verifier')}<a href="#germanium" class="external">Germanium source</a></div>`)}
    ${panel('What counts as a hit?',`<p>All pairs must pass maximally entangled state tests in one shot. Multiplying single-pair probabilities is unsafe. Both measurements must sample one common state and refer to the same sites.</p>
      <p>Enter lower limits after paying for all uncertainty. The browser compares verified lower bounds at different weights. The Python instrument can also construct a matching state and check optimality.</p>`)}
    </div>`;
  function draw(){
    const pairs=2+index,sites=2*pairs,raw=ids.map(id=>$(id).value.trim()),floors=raw.map(chanceInput),d=ref.germanium.cycles[index];
    scene('cyDiagram',w=>cycleDiagram(w,pairs));
    $('cyTable').innerHTML='';
    $('cyBounds').innerHTML=keyval('Split sum ≤',shortBound(d.split_sum_cap,6,true))+keyval('Any input sum ≤',n(d.best_sum).toFixed(7).replace(/0+$/,''));
    if(floors.includes(null)){
      $('cyCall').textContent='Enter two floors between 0 and 1';
      $('cyWhy').textContent='Use at most nine decimal places.';
      exported=null;save.disabled=true;return;
    }
    save.disabled=false;
    const result=cycleEstimate(...floors,pairs);
    const matchings=[0,1].map(j=>Array.from({length:pairs},(_,i)=>[String(2*i+1+j),String((2*i+1+j)%sites+1)]));
    const input={schema:'qr-cover/1',normalization:'joint-all-pairs-maximally-entangled',kind:'design',dimension:2,matchings,
      source:demo?'Atlas illustration':'User-provided sensitivity in the atlas',
      assumptions:'Calibrated joint projections of a common input. Both floors after all corrections.',
      directions:raw.map(reported_lower=>({reported_lower,false_positive_cap:'0',additional_debit:'0'}))};
    exported={input,...result};
    if(result.status==='inconsistent'){
      $('cyCall').textContent='No quantum state meets both floors';
      $('cyWhy').textContent='The sum limit alone can miss an inconsistency. Check joint calibration and common preparation.';return;
    }
    const name=['All '+sites+' joined','Rank ≥ 3 on all pair cuts','Full rank on both, third ≥ 3'];
    const asPct=v=>fmt(BigInt(v.replace('.','')),10000000000n,3)+'%';
    $('cyTable').innerHTML=table(['Condition','Equal weights','Best tested'],result.profiles.map((r,i)=>[name[i],asPct(r.equal_weight_lower),r.excluded&&n(r.weight_lower)<.00001?'Positive at finer precision':asPct(r.weight_lower)]));
    $('cyCall').textContent=result.status==='excluded'?'Some weight must join all '+sites+' spins':'No exclusion for these tested directions';
    $('cyWhy').textContent=(demo?'Illustrative inputs. ':'Entered floors. ')+'All percentages are lower bounds. Giving one observation more weight can uncover a constraint that the simple sum misses. A zero leaves the corresponding property open.';
  }
  const set=(i,a,b)=>{
    index=i;demo=true;
    for(const [j,opt] of Array.from($('cyPairs').options).entries())opt.selected=j===i;
    $('cyPairs').selectedIndex=i;
    $('cyFirst').value=a;$('cySecond').value=b;draw();
  };
  $('cyGe').onclick=()=>set(0,'.76','.64');$('cySkew').onclick=()=>set(0,'.995','.312');
  $('cyRing').onclick=()=>set(2,'.55','.55');$('cyFail').onclick=()=>set(0,'.99','.4');
  $('clear').onclick=()=>set(index,'','');
  return binder(draw,{cyPairs:v=>{index=+v;demo=false},cyFirst:()=>demo=false,cySecond:()=>demo=false});
}

// The five cutoffs are exact after clearing the denominators of each
// score. Their strict radii were rounded to the next attainable integer.
function shotDecision(counts){
  const c=record.shots,weights=c.multipliers.map(BigInt),offsets=c.offsets.map(BigInt);
  const x=counts.map(BigInt);
  const pass=c.tests.map(t=>t.weights.reduce((a,w,i)=>a+x[i]*BigInt(w),0n)>=BigInt(t.minimum));
  const guard=(i,v)=>{const a=v*weights[i]-offsets[i];return a<0n?0n:a};
  const fits=y=>twoFloors(guard(0,y[0]),guard(1,y[1]),2n,BigInt(c.unit));
  const ok=fits(x);
  const windows=ref.order_plan.trials.map((total,i)=>{
    let low=0n,high=BigInt(total);
    for(const t of c.tests){
      const need=BigInt(t.minimum)-t.weights.reduce((s,w,j)=>i===j?s:s+BigInt(w)*x[j],0n);
      if(need>0n){
        const w=BigInt(t.weights[i]);
        if(!w)return null;
        const v=(need+w-1n)/w;
        if(v>low)low=v;
      }
    }
    const test=v=>fits(x.map((k,j)=>j===i?v:k));
    if(low>high||!test(low))return null;
    let a=low;
    while(a<high){
      const m=(a+high+1n)/2n;
      if(test(m))a=m;else high=m-1n;
    }
    return [Number(low),Number(high)];
  });
  return {status:!ok?'check calibration':pass.every(Boolean)?'strict reversal':'unresolved',
    compatible_guard:ok,passing_scores:pass,one_at_a_time:windows};
}
function shotView(){
  const config=record.shots.input,p=ref.order_plan,labels=['Horizontal','Vertical','Diagonal'],ids=['shH','shV','shD'];
  const names=labels.map(s=>s.toLowerCase()),start=names.map(k=>config[k].joint);
  let demo=true;
  view.innerHTML=title('Test a measurement','Could three fixed batches demonstrate a reversal across six physical pairs?',label('Proposed run','amber'))+testNav()+`<div class="layout">
    ${panel('Hits on both pairs in a single trial',`<div class="inputs">${join(ids.map((id,i)=>inputBox(id,labels[i]+' / '+p.trials[i].toLocaleString('en-US'),String(start[i]))))}</div>
      <div class="links"><button id="shPlan">Example</button><button id="shEdge">One short</button><button id="shBad">Conflict</button><button id="clear">Clear</button></div>
      <p id="shCall" class="decision" aria-live="polite"></p><div id="shChoices"></div><p id="shText"></p>
      <p class="small">Each window changes just that row, holding the other two counts fixed. Never combine the three minima or continue sampling until the test passes.</p>`,'','major')}
    ${panel('Why these numbers?',`<dl class="metrics compact">${metric('Total trials',p.total.toLocaleString('en-US'))}${metric('False claim','≤ 1%')}${metric('Miss','≤ 5%')}</dl>
      <p class="small">The two risks assume the fixed protocol and independently established detector limits. The miss bound needs mean detected rates of at least 0.78, 0.66 and 0.80.</p>
      <dl class="facts">${keyval('Equal batches',p.total_if_all_equal.toLocaleString('en-US'))}${keyval('Trials saved',(p.total_if_all_equal-p.total).toLocaleString('en-US'))}${keyval('Direction parameter',n(p.tangent).toFixed(3))}</dl>
      <p>The allocation minimizes the specified Hoeffding sample-size inequalities. Different statistical methods can need different totals.</p>${note('shots','Power calculation')}`)}
    ${panel('One decision',`<p>The first state must have every side pair stronger than both diagonals. The later state must have both diagonals stronger than every side. Count independent trials in the three fixed settings, keeping all losses. The reported risk applies to the combined reversal only.</p>
      <p>Five linear tests must pass together. A separate check withholds the claim if the two initial rates conflict with any common four-qubit state under the stated intervals.</p>
      <div class="links"><a href="#order" class="external">Test probability limits</a><a href="#germanium" class="external">Read the side data</a>${note('order','Pair proof')}</div>`)}
    ${panel('Required calibration',`<p>Joint false positive limit 1%, effect error 0.003 and probability drift 0.005. The first batches use one common input. The diagonal test uses a new preparation. These assumptions require independent controls.</p>
      <p>The count targets are hypothetical. The published germanium experiment supplied the motivation for the first two rates.</p>${note('valence','Readout assumptions')}`)}
    </div>`;
  function draw(){
    const values=ids.map(id=>$(id).value.trim());
    $('shChoices').innerHTML='';
    if(!values.every((s,i)=>/^\d{1,9}$/.test(s)&&Number(s)<=p.trials[i])){
      $('shCall').textContent='Enter whole hit counts within each batch';
      $('shText').textContent='The trial totals are fixed. Use the source instrument to design other batch sizes.';
      exported=null;save.disabled=true;return;
    }
    const counts=values.map(Number),r=shotDecision(counts);
    $('shCall').textContent=r.status==='strict reversal'?'The counts pass the reversal test':r.status==='unresolved'?'No reversal established':'Check the initial rates and calibration';
    const words=['Initial · 12 and 34','Initial · 23 and 14','Later · 13 and 24'];
    $('shChoices').innerHTML=table(['Pairing','Hits','Passing window'],words.map((s,i)=>[s,counts[i].toLocaleString('en-US'),r.one_at_a_time[i]?.map(v=>v.toLocaleString('en-US')).join(' – ')||'None']));
    $('shText').textContent=(demo?'Proposed counts. ':'Entered counts. ')+(r.compatible_guard?
      r.passing_scores.filter(Boolean).length+' of 5 inequalities pass. All are needed for the one predeclared decision.':'Even after allowances the side readouts conflict. No ranking follows.');
    save.disabled=false;
    const input={...config,source:demo?'Atlas count illustration':'User-entered counts under the fixed atlas design'};
    names.forEach((k,i)=>input[k]={trials:p.trials[i],joint:counts[i]});
    exported={input,...r};
  }
  const set=values=>{demo=true;ids.forEach((id,i)=>$(id).value=String(values[i]));draw()};
  $('shPlan').onclick=()=>set(start);$('shEdge').onclick=()=>set([start[0],start[1],4704]);
  $('shBad').onclick=()=>set(p.trials);$('clear').onclick=()=>set(['','','']);
  return binder(draw,Object.fromEntries(ids.map(id=>[id,()=>demo=false])));
}


// The thermal views use checked records for inference. Scales and
// marker positions in the drawings are for display only.
function boundPercent(raw,digits=2,upper=false){
  const [a,b='']=String(raw).split('.');
  return fmt(BigInt(a+b)*100n,10n**BigInt(b.length),digits,upper)+'%';
}
const outward=(raw,d=4,upper=false)=>shortBound(raw,d,upper);
const nth=x=>Number(x).toLocaleString('en-US');
const hintLink=(to,name)=>`<a class="external" href="#${to}">${name}</a>`;
const thLabel=label('Conditional','amber');
const calProfiles=['Dispersion fit','Narrower bandwidth','Effective chain'];
function power10(x,exponent,upper){
  return (x?outward(x,4,upper)+' × ':'')+'10<sup>'+exponent+'</sup>';
}
function temperatureSketch(width,cold,hot){
  const w=Math.max(254,width),a=13,b=w-13,small=w<475;
  const x=t=>a+(b-a)*Math.log(t/.07)/Math.log(110/.07);
  const end=x(n(cold.temperature_K)),start=x(46.1),ink='var(--data)',warm='var(--warn)';
  let p=text(a,17,'Joined factor','start','blue')+text(b,17,'Separable legs','end');
  p+=line(a,46,b,46,'var(--control)',4)+line(a,46,Math.max(end,a+.6),46,ink,5)+line(start,46,b,46,warm,5);
  p+=dot(end,46,5.5,ink)+dot(start,46,4,warm);
  const y=n(hot.temperature_floor_K);
  p+=line(x(y),28,x(y),57,'var(--text)',1.3)+dot(x(y),46,2.5,'var(--text)');
  for(const t of (small?[.07,1,10,110]:[.07,.3,1,3,10,46.1,110])){
    p+=line(x(t),57,x(t),63,'var(--muted)')+text(x(t),78,t,t===.07?'start':t===110?'end':'middle');
  }
  p+=text((a+b)/2,99,'Temperature in K · logarithmic');
  return svg(w,107,p,'The left segment ends at the selected cold comparison. The right segment begins at the sufficient 46.1 K floor for leg separability. A vertical tick marks the chosen warm test.');
}
function twoSites(width,row,d,same){
  const w=Math.max(268,Math.floor(width)),split=d>7;
  const cols=split?[0,1,2,3,d-3,d-2,d-1,d]:Array.from({length:8},(_,i)=>i);
  const gap=split?1.5:0,dx=(w-54)/(7+gap),x=i=>27+dx*(i+(split&&i>3?gap:0));
  const y=a=>61+53*a;
  let body='';
  const edge=(u,v,a,b,state)=>{
    if(state==='separable')return '';
    const attr=state==='open'?'stroke-dasharray="3 4" stroke-width="1.25"':'stroke-width="2.2"';
    return `<line x1="${u}" y1="${v}" x2="${a}" y2="${b}" stroke="var(--data)" ${attr}/>`;
  };
  for(let i=0;i<8;i++){
    body+=edge(x(i),y(0),x(i),y(1),row.pairs.rung.status);
    if(i>0&&cols[i]-cols[i-1]===1){
      for(let a of [0,1])body+=edge(x(i-1),y(a),x(i),y(a),row.pairs.leg.status);
    }
  }
  if(split)for(let a of [0,1])body+=text(w/2,y(a)+3,'···');
  for(let i=0;i<8;i++){
    for(let a of [0,1]){
      const first=!a&&i===0, last=cols[i]===d&&a===(same?0:1);
      if(first||last){
        body+=dot(x(i),y(a),9)+dot(x(i),y(a),6,'var(--ground)');
      }else body+=dot(x(i),y(a),3.1);
    }
  }
  const t=x(cols.indexOf(d));
  body+=text(27,29,'A₀','middle','blue');
  body+=text(t,same?29:147,(same?'A':'B')+'('+d+')',split?'end':'middle','blue');
  body+=text(w/2,183,d+' column step'+(d===1?'':'s')+(same?' · same leg':' · opposite legs'));
  return svg(w,195,body,`Two selected sites separated by ${d} columns. Nearest leg bonds ${row.pairs.leg.status}. Rungs ${row.pairs.rung.status}.${split?' Middle columns omitted.':''}`);
}

function pairMap(){
  const info=ref.pair_map,rows=info.cases;
  let t=0,s=0;
  view.innerHTML=title('Which spins remain entangled in pairs?','At 70 mK a group must span at least 193 rungs. Only immediate neighbors retain two-spin entanglement.',tagModel)+`<div class="layout">
    ${panel('Two spins in the DIMPY ladder',`<figure id="mapPic" class="art"></figure>
    <p class="small">Rings mark the selected spins. Solid bonds must be entangled. A dashed bond is unresolved. Unlinked pairs are separable. Dots between columns indicate omitted sites.</p>
    <p class="decision" id="mapRead" aria-live="polite"></p><dl class="facts" id="mapFacts"></dl>`,'','major')}
    ${panel('Select two sites',`${select('mapT','Zero-field spin temperature',rows.map(r=>n(r.temperature_K)+' K'),t)}
      ${select('mapLeg','Second site',['On the opposite leg','On the same leg'],s)}
      <label class="field">Column separation<input id="mapD" type="text" value="192" inputmode="numeric" spellcheck="false"></label>
      <p class="small">Use 0 and opposite legs to test a rung. Use 1 and the same leg to test a horizontal bond.</p>
      <div class="links"><button type="button" id="mapRung">One rung</button><button type="button" id="mapAlong">One step</button><button type="button" id="mapEnds">192 steps</button></div>`)}
    ${panel('What can survive?',`<dl id="mapTable" class="facts"></dl>
      <p>Tracing out the other spins can destroy a correlation that requires a much larger group. Even if every pair is separable, a larger subsystem can remain entangled.</p>
      <div class="links"><a class="external" href="#dimpy">Measure the group span</a><a class="external" href="#thermal">Test the two whole legs</a></div>`)}
    ${panel('Assumptions and proof',`<p>These are predictions for one uniform isotropic ladder in equilibrium, with nearest-neighbor exchanges only. The ranges are 1.36–1.48 meV on the legs and 0.80–0.84 meV on the rungs. The real material has additional interactions.</p>
      <p>Two auxiliary ladders bound the longest possible pair. Reflections rule out all larger offsets. The result covers every positive temperature in zero field. The measured peak summaries alone still leave the leg split open.</p>
      <div class="links">${note('pairs','All distances')}${source(ref.sources.dimpy[0],'Experiment')}<a class="external" href="#scans">Direct test</a></div>`)}
  </div>`;
  function draw(){
    const row=rows[t],a=$('mapD').value.trim(),d=Number(a),same=Boolean(s);
    const valid=/^(0|[1-9]\d{0,5})$/.test(a)&&!(same&&!d);
    $('mapTable').innerHTML=keyval('Nearest along a leg',row.pairs.leg.status)+keyval('Nearest across a rung',row.pairs.rung.status)+
      keyval('All more distant pairs','separable')+keyval('Required rectangle',row.rectangle_columns_lower?row.rectangle_columns_lower+' rungs':'unresolved');
    save.disabled=!valid;
    if(!valid){
      $('mapRead').textContent=same&&!d&&a==='0'?'Choose two different spins.':'Enter a whole number of steps from 0 to 999999.';
      $('mapFacts').innerHTML='';$('mapPic').innerHTML='';exported=null;return;
    }
    const k=!d?'rung':d===1&&same?'leg':((d%2===0)===same?'same_sublattice':same?'far_leg':'far_cross');
    const state=row.pairs[k],q=state.negative_dot_interval,c=state.concurrence_interval;
    scene('mapPic',w=>twoSites(w,row,d,same));
    $('mapRead').textContent={separable:'This pair is separable.',open:'The two-spin result is open.',entangled:'This pair must be entangled.'}[state.status];
    $('mapFacts').innerHTML=keyval('Concurrence',c[1]==='0.0000000'?'0':n(c[0])+' to '+n(c[1]))+keyval('Negative spin dot product',n(q[0])+' to '+n(q[1]));
    const input={schema:'qr-pair-map/1',kind:info.kind,source:info.source,assumptions:info.assumptions,normalization:info.normalization,
          temperature_K:row.temperature_K,column_offset:d,same_leg:same};
    exported={input,...row,selected:{column_offset:d,same_leg:same,category:k,...state}};
  }
  function preset(leg,d){
    s=leg;$('mapLeg').selectedIndex=leg;$('mapD').value=String(d);draw();
  }
  $('mapRung').onclick=()=>preset(0,0);
  $('mapAlong').onclick=()=>preset(1,1);
  $('mapEnds').onclick=()=>preset(0,192);
  return binder(draw,{mapT:x=>t=+x,mapLeg:x=>s=+x,mapD:()=>{}});
}

function thermal(){
  const sets=ref.field_windows.cases,hot=ref.hot_legs.cases.slice(1);
  let j=2,k=9,l=2;
  const names=sets.map(x=>n(x.temperature_K)+' K · '+x.rungs+(x.rungs===1?' rung':' rungs'));
  view.innerHTML=title('DIMPY in a field','Can a magnetic field hide a structure that every decomposition needs?',tagModel)+`<div class="layout">
   ${panel('The two ends of the temperature range',`<dl class="metrics compact" id="thMetrics"></dl>
     <figure id="thTimeline" class="art"></figure>
     <p class="decision" id="thRead" aria-live="polite"></p><p id="thCold"></p>
     <p class="small">The cold comparison extends down to 70 mK on this chart. The right segment marks a sufficient region for a mixture of independent whole-leg states. The gap is undecided here. A change of classification need not cause a thermodynamic singularity.</p>`,'','major')}
   ${panel('Model settings',`${select('thChoice','Cold point and target',names,j)}
     <div class="range-label"><label for="thField">Common field</label><output for="thField" id="thB"></output></div>
     <input id="thField" type="range" min="0" max="12" value="9">
     ${select('thHot','Warm separability test',hot.map(x=>n(x.temperature_floor_K)+' K and above'),l)}
     <p class="small">Equilibrium spin halves on one isotropic ladder. No interladder terms. Both exchanges lie in the fitted ranges. The uniform field couples to a conserved spin component along the a axis.</p>
     <div class="links">${note('filter','Field proof')}${note('hot-legs','Warm proof')}</div>`)}
   ${panel('How hard would it be to see?',`<dl class="facts thermalFacts" id="thVisibility"></dl><p id="thWhy"></p>
     <p class="small">The comparison uses independent copies of the original window and a fully polarized product as the two alternatives, with equal prior probabilities and a 95% success target. It permits a collective measurement. No filter or discrimination experiment was performed.</p>`)}
   ${panel('A mixture that works',`<p id="thWarm"></p><dl id="thCosts" class="facts"></dl>
     <p class="small">Each series must fit its budget to prove separability by this method. The test allows arbitrary entanglement along each leg and classical correlations between them.</p>
     <div class="links">${hintLink('scans','Test neutron channels')}${source(ref.sources.dimpy[0],'Neutron study')}</div>`)}
   </div>`;
  function draw(){
    const a=sets[j].rows[k],h=hot[l],v=a.visibility,proof=h.proof;
    const field=n(a.field_T),warm=h.status==='leg separable';
    $('thB').value=field+' T';$('thField').setAttribute('aria-valuetext',field+' tesla');
    $('thMetrics').innerHTML=metric('Joined spins ≥',2*a.target_rungs)+metric('Window',nth(a.filtered_columns),'rungs')+metric('Warm limit','46.1','K');
    scene('thTimeline',w=>temperatureSketch(w,a,h));
    $('thRead').textContent='At '+n(a.temperature_K)+' K and '+field+' T, a shared factor is required.';
    $('thCold').textContent='Every pure ensemble of this '+nth(2*a.filtered_columns)+'-spin window needs positive weight on a factor containing '+a.target_rungs+(a.target_rungs===1?' whole rung.':' consecutive whole rungs.')+' The location may vary. This does not settle the reduced state of the rectangle by itself.';
    const tight=v.distance_upper_exponent>0;
    $('thVisibility').innerHTML=keyval('Trace distance ≤',tight?power10(v.distance_coefficient_upper,'−'+v.distance_upper_exponent,true):'1 · trivial')+
      keyval('Copies needed ≥',tight?power10(v.copies_coefficient_lower,v.copies_lower_exponent_for_95_percent,false):'1 · trivial')+
      keyval('Filter success ≥',power10(null,a.success_lower_exponent?'−'+nth(a.success_lower_exponent):'0',false))+
      keyval('Start fraction after filter ≥',boundPercent(a.filtered_unwrapped_fraction_lower,4));
    $('thWhy').textContent=tight?'The unfiltered state can be extremely close to a polarized product. The exact geometric prediction alone cannot establish a detectable effect.':'This field and window leave the discrimination test inconclusive. Try 40 T at 0.07 K.';
    $('thWarm').textContent=warm?'At '+n(h.temperature_floor_K)+' K and above the model admits a leg-separable mixture. The experimental background temperatures of 50 and 110 K are inside the proven region.':'The selected floor is below 46.1 K. Failing the sufficient test leaves that part of the interval open.';
    $('thCosts').innerHTML=proof.open_reason?keyval('Status','Outside series range'):keyval('Interval sum · limit 0.70','≤ '+outward(proof.interval_sum_upper,6,true))+keyval('Marked sum · limit 1','≤ '+outward(proof.marked_sum_upper,6,true));
    exported={material:'DIMPY',kind:'conditional Gibbs model',cold:a,warm:h,guaranteed_floor:hot[2],sources:[...ref.sources.dimpy,...ref.field_windows.sources]};
  }
  return binder(draw,{thChoice:x=>j=+x,thField:x=>k=+x,thHot:x=>l=+x});
}
function tempBars(width,values,selected){
  const w=Math.max(252,width),a=69,b=w-59,grid=[0,.25,.50];
  let p='';
  for(const x of grid){
    const z=a+(b-a)*2*x;
    p+=line(z,8,z,194,'var(--rule)')+text(z,211,(x*100)+'%');
  }
  for(const [i,r] of values.entries()){
    const y=20+27*i,x=a+(b-a)*2*n(r.floor),col=r.ref?'var(--warn)':i===selected?'var(--text)':'var(--data)';
    p+=text(a-11,y+4,r.temp+' K','end')+line(a,y,x,y,col,5)+dot(x,y,3.2,col);
    p+=text(w-2,y+4,r.ref?'Ref.':n(r.floor)>0?boundPercent(r.floor,1):'Open','end',i===selected?'blue':'');
  }
  return svg(w,219,p,'Separate lower bounds on matched sampling weight entangled at each temperature and separable at the last. The seven temperatures are shown as rows.');
}
function cuSeries(){
  const d=ref.temperature_series,keys=Object.keys(d.results);
  let j=0,r=0,k=0,u=0;
  const temps=d.temperature_windows_K.map(([l,h])=>((n(l)+n(h))/2).toFixed(3));
  view.innerHTML=title('Seven temperatures in copper nitrate','What can one warm reference tell us about the same bonds at lower temperatures?',thLabel)+`<div class="layout">
    ${panel('Pairs that must become separable',`<dl class="metrics compact" id="cuSums"></dl><figure id="cuRows" class="art"></figure>
      <p id="cuReading" aria-live="polite"></p><p class="small">Each row compares the same sampling weights with the last point. These are bond fractions only if the weights are equal. Open means no positive floor from this calculation. Populations can differ between rows.</p>`,label('Warm model only'),'major')}
    ${panel('Reference assumptions',`${select('cuRow','Colder observation',temps.slice(0,-1).map(t=>t+' K'),r)}
      ${select('cuProfile','Exchange profile',calProfiles,j)}
      ${select('cuTransfer','Variation from the base case',['Common gain · contact width','Allow 10% gain drift','Allow a 0.05 meV defect','Exchange matrices only'],k)}
      <p class="small" id="cuContact"></p><p class="small">Use twice each listed error and ±0.05 K as simultaneous limits. The cold rows have no thermal model. The warm comparison assumes global equilibrium.</p>
      <div class="links">${note('series','Calibration proof')}${source(d.sources[1],'Seven rows')}</div>`)}
    ${panel('Can one gain fit a stronger model?',`<p>Independently impose the full chain model at both endpoints, using a uniform mean across all strong dimers.</p>
      ${select('cuErrors','Allowance for this separate audit',['Two listed errors','Three listed errors'],u)}
      <dl class="facts" id="cuScales"></dl><p class="decision" id="cuConflict"></p><p id="cuConflictWhy" class="small"></p>`,label('Separate audit','amber'))}
    ${panel('A formula check',`<p>At the warm point, the notebook squares a negative expression. Its displayed formula first takes the larger of that expression and zero.</p>
      <dl class="facts" id="cuSquare"></dl><p class="small">This checks one pair contribution at the notebook’s own scale. It cannot establish the total two-tangle of the crystal.</p>
      <div class="links">${source(d.sources[0],'Notebook')}${hintLink('change','Remove the thermal model')}</div>`)}
    </div>`;
  function draw(){
    const profile=d.results[keys[j]],h=profile.reference_only[k],a=profile.audit[u],model=h.reference_model,rows=h.rows;
    const amt=rows[r].fraction_entangled_then_separable_lower;
    const vals=rows.map((x,i)=>({temp:temps[i],ref:i===6,floor:x.fraction_entangled_then_separable_lower}));
    $('cuSums').innerHTML=metric('Affected weight ≥',n(amt)?boundPercent(amt):'Open')+metric('Gain ≥',outward(h.reference_scale_lower,4))+metric('Reference',temps[6],'K');
    scene('cuRows',w=>tempBars(w,vals,r));
    $('cuReading').textContent=(n(amt)?'At least '+boundPercent(amt)+' of the weight is on pairs with entangled marginals at '+temps[r]+' K.':'The reference cannot force a positive lower fraction at '+temps[r]+' K.')+' Every selected pair is separable at the warm point under the reference assumptions.';
    $('cuContact').textContent=(k===3?'At most '+n(model.budget_meV)+' meV per endpoint, summing the largest singular values of 3 × 3 exchange matrices to exterior spin halves.':'An upper bound of '+n(model.budget_meV)+' meV on the combined spectral width of the single-endpoint contacts of each selected pair.')+' Strong exchange '+model.exchange_meV.map(n).join(' – ')+' meV.';
    $('cuScales').innerHTML=keyval('Cold gain ≥',outward(a.cold_scale_lower,5))+keyval('Warm gain ≤',outward(a.warm_scale_upper,5,true))+keyval('Cold / warm gain ≥',outward(a.scale_ratio_lower,5));
    const bad=a.status==='incompatible';
    $('cuConflict').textContent=bad?'No shared gain fits':'Conflict unresolved';
    $('cuConflictWhy').textContent=(bad?'The cold floor exceeds the warm ceiling. No entanglement conclusion follows from this contradictory combination.':'These necessary intervals overlap. Feasibility of the chain model is still open.')+' This audit never supplies inputs to the chart above.';
    $('cuSquare').innerHTML=keyval('Before clipping','−0.073920…')+keyval('Squared immediately','0.005464…')+keyval('Clip, then square','0');
    exported={material:'Copper nitrate',kind:d.kind,profile:keys[j],selected_row:r,reference_only:h,separate_model_audit:a,temperature_windows_K:d.temperature_windows_K,formula_check:d.central_pair_squares.at(-1),data_sha256:d.data_sha256,notebook_sha256:d.notebook_sha256,sources:d.sources};
  }
  return binder(draw,{cuProfile:x=>j=+x,cuTransfer:x=>k=+x,cuRow:x=>r=+x,cuErrors:x=>u=+x});
}


function scatterStrip(width,values,pos,labelx,labels,maxx,maxy){
  const w=Math.max(255,width),left=39,right=w-23;
  let p='';
  for(let j=0;j<=2;j++){
    const y=151-j*65;
    p+=line(left,y,right,y)+text(left-7,y+4,Math.round(100*maxy*j/2)+'%','end');
  }
  for(const x of labels){
    const xx=left+(right-left)*x/maxx;
    p+=text(xx,173,(100*x).toFixed(0)+'%');
  }
  for(const [i,[x,y]] of values.entries()){
    const xx=left+(right-left)*x/maxx,yy=151-y*130/maxy;
    p+=line(xx,151,xx,yy,i===pos?'var(--text)':'var(--control)',i===pos?2:1);
    if(i!==pos)p+=dot(xx,yy,3.6);
  }
  const [u,v]=values[pos],x=left+(right-left)*u/maxx,y=151-v*130/maxy;
  p+=dot(x,y,6.5,'var(--text)')+dot(x,y,4,'#ffffff')+text((left+right)/2,198,labelx);
  return svg(w,205,p,'Checked sample points. The lower bound on the fraction losing entanglement falls as the permitted relative spread increases.');
}
function changeView(){
  const d=ref.pair_change;
  let same=0,drift=0,i=5;
  const opts=d.groups[0].cases.slice(17).map(x=>Number((100*n(x.relative_rms)).toFixed(2))+'%');
  view.innerHTML=title('Did the same copper bonds lose entanglement?','A calibration from the cold fit and a proposed tensor measurement replace the thermal model.',label('Design','amber'))+`<div class="layout">
    ${panel('Weight that goes from entangled to separable',`<dl class="metrics compact" id="chgMetrics"></dl><figure id="chgPlot" class="art"></figure>
      <p id="chgDecision" class="decision" aria-live="polite"></p><p id="chgInfo"></p>
      <p class="small">The program searches all allowed common gains jointly. The cold and warm extremes shown separately may require different gains. The fraction refers to sampling weight, or bond count with equal weights.</p>`,'','major')}
    ${panel('Warm variation at 7 K',`${select('chgR','Maximum relative spread',opts,i)}
     ${select('chgD','Warm gain drift',['None','0.5%','1%','1.3%'],drift)}
     ${select('chgSame','Warm pair states',['Allow different states','Assume identical states'],same)}
     <p class="small">Use zero one-site moments. Spread is the root mean square deviation of the warm correlation tensors from their common isotropic reference, relative to its norm. The tabulated averages cannot measure it.</p>
     <div class="links">${note('pair-change','Sharpness and tensor design')}${hintLink('series','Seven temperatures')}</div>`)}
    ${panel('A different question about amount',`<p>With common gain and spin rotation symmetry of each warm pair, the mean concurrence drops by at least <strong id="chgDrop"></strong>. Pair strengths can decrease without reaching zero.</p>
      <p>The cold fit needs a total absolute error no larger than 0.40, and each of the seven normalized readings must be within twice its listed error. These are sensitivity assumptions.</p>
      <div class="links">${source(ref.temperature_series.sources[2],'Cold study')}${note('pair-change','Proof of the decrease')}</div>`)}
    ${panel('What an average can hide',`<p id="chgAlt"></p><p>Both groups have rotation-invariant pairs. Their weight and placement persist at the two endpoints. This construction fits the bands with a common gain. It uses no constraint from the proposed tensor test.</p>`)}
    </div>`;
  function draw(){
    const g=d.groups[4*same+drift],rows=g.cases.slice(17),r=rows[i];
    const amt=r.infimum,alt=d.no_loss_example,need=r.status==='change required',b=g.thresholds[1];
    $('chgMetrics').innerHTML=metric('Loss ≥',n(amt[0])?boundPercent(amt[0]):'0%')+
      metric('Cold share ≥',boundPercent(r.cold_fraction_floor))+metric('Warm share ≤',boundPercent(r.warm_fraction_supremum,2,true));
    scene('chgPlot',w=>scatterStrip(w,rows.map(a=>[n(a.relative_rms),n(a.infimum[0])]),i,'Relative tensor spread',[0,.04,.08,.12,.16],.16,.5));
    $('chgDecision').textContent=need?'Some matched bonds must lose entanglement':'The same entangled bonds can survive';
    $('chgInfo').textContent='From the 0.293 K point to the 7.006 K point. '+(b?'The limiting spread lies between '+boundPercent(b[0],6)+' and '+boundPercent(b[1],6,true)+'.':'This gain allowance admits zero loss even at zero spread.');
    $('chgDrop').textContent=outward(d.decrease[0].mean_concurrence_decrease_floor,5);
    $('chgAlt').innerHTML='With no spread constraint, two populations can keep <strong>about '+(100*n(alt.common_entangled_fraction)).toFixed(2)+'%</strong> of the sampling weight entangled at both endpoints and the rest separable.';
    exported={material:'Copper nitrate',kind:d.kind,input:record.warmInputs.change,assumed_anchor:'1/2',selected:r,relative_boundary:b,unanchored:d.unanchored,amount_at_common_gain:d.decrease[0],unconstrained_example:alt,sources:ref.temperature_series.sources};
    exported.input={...exported.input,relative_rms:r.relative_rms,warm_gain_drift:r.warm_gain_drift,identical_warm_pairs:r.identical_warm_pairs,
      assumptions:'A common matched population, first magnitude at least 0.50, zero one-site moments, selected tensor spread, gain allowance and equivalence flag. A design hypothesis only.'};
  }
  return binder(draw,{chgR:x=>i=+x,chgD:x=>drift=+x,chgSame:x=>same=+x});
}
function pairRange(width,rows,pos){
  const w=Math.max(260,width),left=49,b=w-14;
  let a=text(left,13,'Entangled','start','blue')+text(b,13,'Separable','end');
  const y=t=>155-(t-.30)*290;
  for(const f of [.3,.4,.5,.6,.7]){
    const v=y(f);
    a+=line(left,v,b,v,f===.5?'var(--warn)':'var(--rule)')+text(left-6,v+4,f.toFixed(1),'end');
  }
  for(const [i,row] of rows.entries()){
    const x=left+(b-left)*(i+.5)/rows.length,lo=y(n(row.singlet[0])),hi=y(n(row.singlet[1]));
    const col=row.status==='entangled'?'var(--data)':row.status==='separable'?'var(--pos)':'var(--muted)';
    if(i===pos)a+=`<rect x="${x-7}" y="${hi-6}" width="14" height="${lo-hi+12}" rx="4" stroke="var(--text)" fill="none"/>`;
    a+=line(x,lo,x,hi,col,3.5)+dot(x,lo,2.8,col)+dot(x,hi,2.8,col);
    a+=text(x,174,({entangled:'E',open:'?',separable:'S'})[row.status]);
    if([0,3,7,11].includes(i))a+=text(x,191,n(row.temperature_K[0]));
  }
  a+=text((left+b)/2,212,'Selected temperatures in K');
  return svg(w,220,a,'Singlet probability intervals against one half. Equally spaced columns are selected temperatures. An S marks a zero concurrence ceiling from all filtered witnesses.');
}
function heatPair(){
  const pages=ref.pair_heat.profiles,names=Object.keys(pages);
  let profile=0,mode=1,i=3;
  const temps=pages.dispersion.width.map(r=>n(r.temperature_K[0])+' K');
  view.innerHTML=title('One copper pair in an unknown environment','Can the reduced state of a selected strong bond be classified without solving the entire crystal?',tagModel)+`<div class="layout">
    ${panel('Singlet probability at twelve test points',`<dl class="metrics compact" id="soloRead"></dl><figure id="soloChart" class="art"></figure>
     <p class="decision" id="soloResult" aria-live="polite"></p><p id="soloState"></p>
     <p class="small">The highlighted column is the selected temperature. E means entangled, a question mark means open, and S means separable. Columns are evenly spaced for readability. The open interval between the results does not locate a phase transition.</p>`,'','major')}
    ${panel('Contact assumptions',`${select('soloProfile','Strong exchange',calProfiles,profile)}
      ${select('soloMode','Other couplings',['Combined spectral width','Separate exterior spin halves'],mode)}
      ${select('soloT','Test temperature',temps,i)}
      <p id="soloBudget" class="small"></p><div class="links">${note('pair-heat','Proof and scope')}${hintLink('series','Use a warm reference')}</div>`)}
    ${panel('What establishes separability?',`<p>A singlet probability above one half suffices to detect entanglement. Falling below that threshold alone cannot establish separability for an arbitrary mixed pair.</p>
      <p>The second inequality bounds every filtered two-spin witness. A zero upper bound on concurrence proves separability. There is no assumption that the exterior is unpolarized or noninteracting.</p>`)}
    ${panel('What remains after tracing out the rest?',`<p>This result describes the original selected pair. It differs from sharing a larger factor, and from the correlations that could be recovered by measuring nearby spins.</p>
      <div class="links">${hintLink('bridges','Compare two dimers')}${note('bridges','Exchange sources')}</div>`)}
  </div>`;
  function draw(){
    const list=pages[names[profile]][mode?'distinct':'width'],r=list[i];
    $('soloRead').innerHTML=metric('Temperature',n(r.temperature_K[0]),'K')+metric('Concurrence ≥',outward(r.concurrence[0],5))+metric('Concurrence ≤',outward(r.concurrence[1],5,true));
    $('soloResult').textContent=r.status==='open'?'Both possibilities are open':r.status==='entangled'?'Every covered pair is entangled':'Every covered pair is separable';
    $('soloState').textContent='The singlet probability lies between '+outward(r.singlet[0],6)+' and '+outward(r.singlet[1],6,true)+'. The classification uses the unrounded rational bounds.';
    $('soloBudget').textContent='Global Gibbs equilibrium. Strong bond '+r.exchange_meV.map(n).join(' – ')+' meV. '+(mode?'No shared exterior neighbor. Sum of the largest singular values of the 3 × 3 exchange matrices per endpoint at most ':'Combined width of all single-endpoint contacts at most ')+n(r.budget_meV)+' meV. No other terms touch the pair.';
    scene('soloChart',w=>pairRange(w,list,i));
    exported={material:'Copper nitrate',kind:ref.pair_heat.kind,profile:names[profile],selected:r,sources:ref.sources.bridges};
  }
  return binder(draw,{soloT:x=>i=+x,soloProfile:x=>profile=+x,soloMode:x=>mode=+x});
}


function layerTurns(width,active){
  const w=Math.max(248,width),ink='var(--data)',base='#c0c0c0';
  let p='';
  for(const [k,angle] of [-31,31].entries()){
    const cx=w*(k ? .75 : .25),cy=85,v=angle*Math.PI/180,u=Math.cos(v),s=Math.sin(v);
    const step=Math.min(28,(w/2-25)/5.8);
    const pos=(col,row)=>[cx+step*(col*u-row*s*.69),cy+step*(col*s+row*u*.69)];
    for(let row=-2;row<=2;row++){
      const a=pos(-2,row),b=pos(2,row);
      p+=line(...a,...b,base,1.6);
      if(!row)p+=line(...pos(-1,0),...pos(1,0),ink,3);
      for(let c=-2;c<=2;c++){
        const [x,y]=pos(c,row),marked=!row&&Math.abs(c)<2;
        p+=dot(x,y,marked?4.5:2.8,marked?ink:base);
      }
    }
    p+=text(cx,181,k?'Next layer':'One layer');
  }
  const cx=w/2,cy=85;
  if(w>400){
    p+=line(cx-18,cy+11,cx+18,cy-11,'var(--muted)')+line(cx-18,cy-11,cx+18,cy+11,'var(--muted)');
    p+=text(cx,cy-22,'62°');
  }
  p+=text(cx,207,active?'The triple mean changes':'Three sites in chain order');
  return svg(w,216,p,'Two successive copper layers. The strong chains turn by 62 degrees. The three highlighted sites identify a selected triple, with two nominal steps of 5.507 angstrom each.');
}
function vanadate(){
  const m=ref.vanadate,src=m.inputs.sources;
  let i=2,j=1,k=1,b=2;
  const temps=['0.20','0.25','0.40','0.50','1.00'],costs=['0','0.08','0.10','0.15','0.20','0.25','0.30','0.40'],debits=['0.15','0.25','0.30','0.35','0.45','0.60'];
  view.innerHTML=title('BaNa₂Cu(VO₄)₂','Follow the strong copper chains as their direction turns by 62° between layers.',label('Conditional endpoints','amber'))+`<div class="layout">
    ${panel('Three consecutive spins, averaged in chain order',`<dl class="metrics compact" id="vaStats"></dl><figure id="vaLattice" class="art"></figure>
      <p class="decision" id="vaDecision" aria-live="polite"></p><p id="vaReading"></p>
      <p class="small">The warm endpoint requires a separate total entropy floor at 20 K. The printed integral has a consistency problem, tested below. The drawing identifies a window, without locating a particular entangled triple.</p>`,'','major')}
    ${panel('Test the assumptions',`${select('vaTemp','Cold ceiling',temps.map(t=>t+' K'),i)}
      ${select('vaCost','Other trial costs per chain spin',costs.map(c=>c+' K'),j)}
      ${select('vaDebit','Downward correction at 20 K',debits.map(c=>c+' J/mol K'),k)}
      <p id="vaCaveat" class="small"></p>
      <p class="small">Use 5.5 K or greater for the exchange, equilibrium at the cold endpoint, at least 95% chain spins, and a time-reversal invariant triple mean when warm. All are hypotheses.</p>
      <div class="links">${note('vanadate','Model and proof')}${source(src[2],'Crystal and bonds')}</div>`)}
    ${panel('What changes on the actual bonds?',`<div id="vaTable"></div>
      <p id="vaLoss"></p><p class="small">The counts refer to the same equally weighted links in both samples. Each individual pair is considered after all other spins are discarded.</p>`)}
    ${panel('Check the printed integral',`<p>The reported 5.83 J/mol K exceeds the spin-half maximum. Read the printed expression literally as heat accumulated from 2 to 20 K. Allow 0.25 J/mol K downward in this separate test.</p>
      ${select('vaAudit','Exchange, extra heat and peak cap',['5.6 K · 0.10 K · 0.323 R','6.8 K · 0.35 K · 0.35 R','7 K · 0.60 K · 0.35 R','7 K · 0.60 K · 0.40 R'],b)}
      <dl class="facts" id="vaHeat"></dl><p id="vaWhy" class="small"></p>
      <div class="links">${source(src[1],'Fig. 6')}${hintLink('heat','Test another integral')}</div>`,label('Independent audit','amber'))}
  </div>`;
  function draw(){
    const a=m.cases[(i*costs.length+j)*debits.length+k],cold=a.cold,hot=a.warm,worked=a.aligned_triple_change;
    const test=m.audits[b],d=n(a.pair_loss_fraction_lower)>0,three=cold.three_spins==='genuine';
    $('vaStats').innerHTML=metric('Pair loss ≥',d?boundPercent(a.pair_loss_fraction_lower):'Open')+
       metric('Cold genuine ≥',three?boundPercent(cold.aligned_genuine_weight_lower):'Open')+metric('Warm triple',hot.three_spins==='open'?'Open':'Biseparable');
    scene('vaLattice',w=>layerTurns(w,worked));
    $('vaDecision').textContent=worked?'The aligned mean loses genuine three-spin entanglement':three?'Cold triple certified · warm status open':hot.three_spins==='biseparable'?'Warm triple biseparable · cold status open':'The three-spin change remains open';
    $('vaReading').textContent=(worked?'At the cold point no mixture of smaller groups can explain this mean. At 20 K a mixture of states split across one of the three cuts exists. ':'Changing the tests can leave the triple question open even when the two-spin result holds. ')+'An inference about a specific triple needs equivalent windows or other location information.';
    $('vaCaveat').textContent=(i<2?'Extrapolation. The cold heat measurements stop at 0.4 K. ':'')+'Magnetic order is reported below about 0.25 K. These endpoints cannot locate a transition.';
    $('vaTable').innerHTML=table(['Quantity',temps[i]+' K · lower','20 K · upper'],[
      ['Entangled links',boundPercent(cold.entangled_edge_fraction_lower),boundPercent(hot.entangled_edge_fraction_upper,2,true)],
      ['Mean concurrence',outward(cold.mean_concurrence_lower,5),outward(hot.mean_concurrence_upper,5,true)]]);
    $('vaLoss').textContent=(d?'At least '+boundPercent(a.pair_loss_fraction_lower)+' of chain links must become separable. ':'The count alone is unresolved. ')+(n(a.mean_concurrence_decrease_lower)>0?'Mean concurrence must fall by at least '+outward(a.mean_concurrence_decrease_lower,4)+'.':'The direction of change is open.');
    $('vaHeat').innerHTML=keyval('Tested floor','5.58 J/mol K')+keyval('Possible increment ≤',outward(test.entropy_increment_upper_J_per_mol_K,5,true)+' J/mol K');
    $('vaWhy').textContent=test.status==='incompatible'?'The increment falls short by at least '+outward(test.unaccounted_entropy_lower_J_per_mol_K,4)+' J/mol K. The integration window, baseline or physical assumptions need checking.':'The ceiling allows this increment. That does not establish the integral or the baseline.';
    exported={material:m.inputs.material,kind:m.kind,inputs:m.inputs,endpoints:a,independent_integral_audit:test,sources:src};
  }
  return binder(draw,{vaTemp:x=>i=+x,vaCost:x=>j=+x,vaDebit:x=>k=+x,vaAudit:x=>b=+x});
}


function levelChart(width,rows,j){
  const w=Math.max(252,width),a=44,b=w-12,x=p=>a+(b-a)*p/.03;
  const y=v=>166-142*(v-4.3)/2.0;
  let g='';
  for(const s of [4.5,5,5.5,6])g+=line(a,y(s),b,y(s))+text(a-7,y(s)+4,s.toFixed(1),'end');
  for(const t of [0,.01,.02,.03])g+=text(x(t),184,Math.round(t*100)+'%',t===.03?'end':'middle');
  const lower=rows[j].entropy_lower_J_per_mol_K;
  g+=line(a,y(n(lower)),b,y(n(lower)),'var(--warn)',2);
  rows.forEach((r,i)=>{
    const u=x(n(r.higher_level_probability_upper)),v=y(n(r.required_entropy_J_per_mol_K_upper));
    if(i===j)g+=dot(u,v,7,'var(--text)');
    g+=dot(u,v,i===j?4.8:3.2,i===j?'#ffffff':'var(--data)');
  });
  g+=text(a,12,'J/mol K','start')+text((a+b)/2,207,'Allowed excited population');
  return svg(w,216,g,'Sufficient entropy thresholds at fixed population caps. The horizontal line is the assumed lower bound on the ion entropy. An open circle marks the selected comparison.');
}
function levelView(){
  let i=0,j=5,k=3,a=0;
  const d=ref.levels,input=d.inputs,src=input.sources;
  view.innerHTML=title('Ytterbium selenides','At 15 K, can two ground doublets remain entangled after all other ions are traced out?',label('Reported plateau · conditional','amber'))+`<div class="layout">
    ${panel('A test at every fixed displacement',`<dl class="metrics compact" id="lvStats"></dl>
      <figure id="lvCut" class="art"></figure><p class="small">Dots give sufficient entropy thresholds. The horizontal line shows the corrected floor. Both ions must occupy the target doublet.</p><p class="decision" id="lvDecision" aria-live="polite"></p>
      <p id="lvScope"></p>`,'','major')}
    ${panel('Choose a specimen and allowances',`${select('lvMat','Reported plateau',input.materials,i)}
     ${select('lvDebit','Downward correction',input.debits_J_per_mol_K.map(s=>s+' J/mol K'),k)}
     ${select('lvExcited','Higher levels · average cap',input.probabilities.map(p=>Number((100*n(p)).toFixed(2))+'%'),j)}
     ${select('lvEquiv','Translation hypothesis',['Allow inequivalent sites','Equivalent states and projectors'],a)}
     <p class="small">Xing and colleagues reported about 5.8 J/mol K above 10 K after lattice subtraction. Both budgets must be supplied independently. Neither is a reported confidence interval.</p>
     <div class="links">${source(src[1],'Heat measurements')}${note('levels','Check the derivation')}</div>`)}
    ${panel('Can the proposed population cap be justified?',`<div id="lvMix"></div>
      <p class="small">A measured line energy cannot by itself bound the mixing with the excited levels. This separate calculation never supplies an assumption to the chart automatically.</p>`)}
    ${panel('What the mean can hide',`<p>A translated mixture of singlet coverings and an ensemble of parallel spins can have identical entropy density. Unobserved level labels can carry the rest of the entropy.</p>
      <p id="lvAmt"></p><div class="links">${note('amount','Concurrence proof')}${hintLink('entropy','Test an entropy floor')}</div>`)}
    </div>`;
  function draw(){
    const row=d.rows[j],r=a?record.warmInputs.translated[j][k]:row.checks[k],fit=i===0?row.kybse2_model:null;
    const bad=r.status==='inconsistent',ok=r.status.endsWith('separable'),all=ok&&a;
    $('lvStats').innerHTML=metric('Assumed floor',outward(r.entropy_lower_J_per_mol_K,2),'J/mol K')+
       metric('Sufficient floor',outward(r.required_entropy_J_per_mol_K_upper,4,true),'J/mol K')+metric('Specimen',input.materials[i]);
    scene('lvCut',w=>levelChart(w,d.rows.map(t=>t.checks[k]),j));
    $('lvDecision').textContent=bad?'The entropy floor is too high for this level budget':all?'Every projected pair is separable':ok?'The projected pair average is separable':'The sufficient test remains open';
    $('lvScope').textContent=bad?'A spin half alone accommodates at most 5.76315 J/mol K. Check the background and spin count before using this value.':(ok?(all?'Each translated pair has the same state. ':'Some individual pairs can still be entangled. Average over translated positions before selecting the two doublets. '):'A larger population allowance permits more entropy in the level labels. ')+'This comparison concerns each fixed nonzero displacement in a lattice with one magnetic ion per primitive cell. Nothing here establishes separability of the full ion states.';
    $('lvMix').innerHTML=i?'<p>RbYbSe₂ needs its own calibration. The KYbSe₂ excitation fit has not been transferred to this specimen.</p>':!fit?'<p>Exactly zero occupation of higher levels is not established by a finite gap.</p>':`<p>For KYbSe₂ only, assume a 16.8 meV bare gap, 2 meV diagonal allowance, 0.70 meV mixing norm and global equilibrium. The sufficient check ${fit.sufficient?'passes':'is inconclusive'} at this cap.</p><dl class="facts">${keyval('Margin ≥',outward(fit.margin_lower_meV,5)+' meV')}</dl><div class="links">${source(src[2],'Crystal-field fit')}</div>`;
    $('lvAmt').textContent=bad?'No inference from an inconsistent capacity.':all?'Translation equivalence converts the averaged exclusion to a statement about each selected pair.':'Without translation symmetry the mean concurrence among successful pairs at each displacement is at most '+outward(r.successful_weight_mean_concurrence_upper,5,true)+'.';
    const inp={...record.warmInputs.levels,source:input.materials[i]+'. '+input.thermal_source,assumptions:'One site per primitive cell. Population cap supplied externally, separate from the model check. State and projector equivalence only if flagged.',
      translation_equivalent:!!a,higher_level_probability_upper:r.higher_level_probability_upper,debit_J_per_mol_K:r.debit_J_per_mol_K};
    delete inp.mixing;
    exported={material:input.materials[i],kind:d.kind,input:inp,selected:r,independent_mixing_test:fit,sources:i?src.slice(0,2):src};
  }
  return binder(draw,{lvMat:x=>i=+x,lvExcited:x=>j=+x,lvDebit:x=>k=+x,lvEquiv:x=>a=+x});
}


// Compare the original decimal inputs against outward molar constants
// from the rational Python proof. Never use display values to decide.
const calInputs=ids=>ids.map(id=>$(id).value.trim());
const calFloor=x=>x>0n?x:0n;
const calCap=(x,b)=>x>b?b:x;
function entropyCheck(raw,sym){
  const [t,initial,debit,cold]=raw.map(decimal);
  if([t,initial,debit,cold].some(x=>x===null||x<0n)||!t||cold*4n>3n*unit)return null;
  const p=record.warmInputs.entropy,scale=BigInt(p.multiplier);
  const u=calFloor(initial-debit)*scale;
  const input={schema:'qr-entropy/1',kind:'design',normalization:'spin-half-magnetic-entropy-per-mole-of-spins',
    source:'Direct zero-field entropy entry in Quantum Ruler',assumptions:'A common uniformly sampled perfect matching of spin halves and the selected bulk symmetries. The warm floor uses a separate transfer allowance. The cold magnitude is an independent lower bound.',
    temperature_K:raw[0],field_T:'0',symmetry:sym,
    heat:{baseline_through_K:raw[0],baseline_lower_J_per_mol_spin_K:raw[1],bins:[],total_debit_J_per_mol_spin_K:raw[2]},
    matching:{cold_magnitude_lower:raw[3],warm_magnitude_lower:'0'}};
  const free=BigInt(p.maximum_upper)-u;
  const out={input,entropy_lower_J_per_mol_K:fmt(u,scale*unit,9)};
  if(free<0n)return {...out,status:'inconsistent'};
  if(u>BigInt(p.maximum_lower))return {...out,status:'precision open'};
  const cost=BigInt(p.edge_price_lower),price=BigInt(p.matching_price_lower),path=BigInt(p.path_price_lower);
  const all=sym==='bravais'?free<=cost:sym!=='no-symmetry'&&2n*free<=cost;
  const nonRung=sym==='symmetric-ladder'&&free<=cost;
  const f=calFloor(2n*cold-unit/2n),twice=all?0n:2n*free;
  const loss=calFloor(f*cost-twice*unit),drop=f*price-calCap(twice,price)*unit;
  return {...out,status:all?'all pairs separable':nonRung?'only rung pairs may be entangled':'open',
    path_per_spin_upper:fmt(all?0n:calCap(free,cost),cost,10,true),
    path_concurrence_upper:fmt(all?0n:calCap(free,path),path,10,true),
    matching_fraction_upper:fmt(calCap(twice,cost),cost,10,true),
    loss_lower:fmt(loss,unit*cost,10),loss_required:loss>0n,
    matching_concurrence_upper:fmt(calCap(twice,price),price,10,true),
    mean_drop_lower:fmt(drop,unit*price,10).replace('−','-')};
}
function entropyRuler(width,r){
  const w=Math.max(width,249),a=9,b=w-8,z=t=>a+(b-a)*Math.min(1,t/5.763146321644);
  let p=line(a,71,b,71,'var(--control)',5)+line(a,71,z(n(r.entropy_lower_J_per_mol_K)),71,'var(--data)',5);
  for(let j=0;j<3;j++){
    const t=[4.5671854,5.1651659,5.4641561][j],y=14+17*j,xx=z(t);
    p+=text(a,y,['Repeated displacement','Complete matching','Half a matching'][j],'start')+line(xx,y-5,xx,75,'var(--warn)',1.5);
  }
  p+=dot(z(n(r.entropy_lower_J_per_mol_K)),71,5,'var(--text)')+text(a,96,'0','start')+text((a+b)/2,96,'J/mol K')+text(b,96,'R ln 2','end');
  return svg(w,104,p,'Entropy relative to the spin-half maximum. Thresholds correspond to paths, a full matching and half of a matching.');
}
function entropyView(){
  const ids=['enT','enGross','enDebit','enCold'],sym=['no-symmetry','bravais','ladder','symmetric-ladder'];
  let a=0;
  view.innerHTML=testNav()+title('Magnetic entropy','How many pairs can stay entangled in a magnet with this much entropy?',label('Measurement test'))+`<div class="layout">
    ${panel('Pair limits at the warm point',`<dl id="enStats" class="metrics compact"></dl><figure id="enChart" class="art"></figure>
      <p class="decision" id="enDecision" aria-live="polite"></p><p id="enNote"></p>
      <dl class="facts" id="enFacts"></dl>`,'','major')}
    ${panel('One mole of spin halves',`<div class="inputs">${inputBox('enT','Warm point (K)','7')}${inputBox('enGross','Entropy (J/mol K)','5.5')}${inputBox('enDebit','Debit (J/mol K)','0.02')}${inputBox('enCold','Cold −spin dot ≥','0.50')}</div>
      ${select('enSym','Symmetry of the warm state',['None assumed','One spin per translation cell','Rung translations','Rung translations and leg exchange'],a)}
      <p class="small">Enter total magnetic entropy at zero field. Subtract a debit covering lattice, impurity and temperature uncertainty. For loss, use the same uniformly sampled perfect matching and a calibrated cold lower limit. Enter 0 for no anchor.</p>
      <div class="seg"><button id="enDemo">Example</button><button id="enAbove">Over capacity</button><button id="clear">Clear</button></div>`)}
    ${panel('What the thresholds mean',`<p>In a crystal with one spin per primitive translation cell, the same displacement traces paths through almost all spins. A matching uses disjoint pairs. The expense in entropy is different for the two arrangements.</p>
      ${table(['Arrangement','Sufficient J/mol K'],[['Paths across the sample','4.56719'],['Perfect matching','5.16517'],['Half a matching','5.46416']])}
      <p class="small">A high entropy can exclude every entangled pair while leaving larger groups undecided. Individual conclusions require the stated symmetries in the bulk.</p>`)}
    ${panel('What can supply a lower limit?',`<p>Use a calibrated heat integral and a justified baseline. The Python instrument also accepts two reversible magnetic work curves. It needs their signed difference, including parts where the curves cross.</p>
      <div class="links">${note('entropy','Entropy proof')}${note('amount','Pair strength')}${hintLink('heat','Check a heat window')}${hintLink('levels','Higher levels')}</div>`)}
  </div>`;
  function draw(){
    const r=entropyCheck(calInputs(ids),sym[a]);exported=r;save.disabled=!r;
    $('enStats').textContent='';$('enFacts').textContent='';$('enChart').textContent='';$('enNote').textContent='';
    if(!r){$('enDecision').textContent='Use nonnegative decimals, a positive temperature and a cold limit at most 0.75.';return}
    if(!r.loss_lower){
      $('enDecision').textContent=r.status==='inconsistent'?'Above the spin-half capacity':'Capacity unresolved at this precision';
      $('enNote').textContent='Check the spin census, lattice subtraction and normalization. No state conclusion is drawn.';return
    }
    $('enStats').innerHTML=metric('Entropy ≥',outward(r.entropy_lower_J_per_mol_K,3),'J/mol K')+metric('Warm pairs ≤',boundPercent(r.matching_fraction_upper,2,true))+metric('Loss ≥',boundPercent(r.loss_lower));
    scene('enChart',w=>entropyRuler(w,r));
    $('enDecision').textContent=r.status==='all pairs separable'?'All individual pairs are separable':r.status!=='open'?'Only rung pairs could still be entangled':r.loss_required?'Some matched pairs must lose entanglement':'Pair loss remains open';
    $('enNote').textContent='The pair percentages refer to a perfect matching on the same sites. '+(r.loss_required?'At least '+boundPercent(r.loss_lower)+' of the bonds are entangled when cold and separable when warm. ':'A zero lower limit cannot settle the change. ')+'The path limits below apply to any separate selection of disjoint paths.';
    $('enFacts').innerHTML=keyval('Entangled path links / spin ≤',outward(r.path_per_spin_upper,5,true))+keyval('Sum of path concurrences / spin ≤',outward(r.path_concurrence_upper,5,true))+keyval('Warm mean concurrence on matching ≤',outward(r.matching_concurrence_upper,5,true))+keyval('Drop in mean concurrence ≥',outward(r.mean_drop_lower,5));
  }
  const preset=v=>{ids.forEach((id,j)=>$(id).value=v[j]||'');draw()};
  $('enDemo').onclick=()=>preset(['7','5.5','.02','.50']);
  $('enAbove').onclick=()=>preset(['20','5.83','0','0']);
  $('clear').onclick=()=>preset([]);
  return binder(draw,{...Object.fromEntries(ids.map(id=>[id,()=>{}])),enSym:x=>a=+x});
}


function logCeiling(u,v){
  // log(u/v) for u >= v > 0. Match the 15-term series and the
  // intermediate rounding of entropy_paths._log, including at 2.
  let k=0n;
  while(u>=2n*v){v*=2n;k++}
  const z=10n**17n,x=(z*u+v-1n)/v;
  function series(a,b){
    const den=a+b,num=a-b;
    let c=1n;
    for(let t=1n;t<=31n;t+=2n)c*=t;
    let s=0n;
    for(let t=1n;t<31n;t+=2n)s+=(c/t)*num**t*den**(31n-t);
    return [2n*(s*(den*den-num*num)+(c/31n)*num**31n*den*den),c*den**31n*(den*den-num*num)];
  }
  const [a,b]=series(x,z),[c,d]=series(2n,1n),scale=10n**15n;
  return ((a*d+k*c*b)*scale+b*d-1n)/(b*d);
}
function heatCheck(raw){
  const [lo,hi,j,b,peak,ent,debit]=raw.map(decimal);
  if([lo,hi,j,b,peak,ent,debit].some(x=>x===null||x<0n)||!lo||hi<=lo||!j||!peak)return null;
  const q=45639n*j+100000n*b;
  const d=100000n*peak;
  const end=calCap(hi*d,lo*d+q*unit);
  const ceiling=logCeiling(end,lo*d)*peak*831446261815324n;
  const demand=calFloor(ent-debit)*10n**29n,scale=unit*10n**29n;
  const input={schema:'qr-heat-audit/1',kind:'design',normalization:'temperature-integral-per-mole-of-spin-halves',
    source:'Quantum Ruler heat window entry',assumptions:'A stable zero-field spin-half chain Hamiltonian. The peak cap covers the full nonnegative magnetic heat curve. Other terms fit the extra energy budget. This tests the literal increment alone.',
    integration_start_K:raw[0],integration_end_K:raw[1],exchange_upper_K:raw[2],extra_heat_budget_K_per_spin:raw[3],
    heat_capacity_over_R_upper:raw[4],reported_entropy_increment_J_per_mol_K:raw[5],downward_allowance_J_per_mol_K:raw[6]};
  return {input,status:demand>ceiling?'incompatible':'open',maximum_heat_over_R_K:fmt(q,100000n*unit,10,true),
    latest_filled_temperature_K:fmt(end,d*unit,10,true),entropy_increment_upper_J_per_mol_K:fmt(ceiling,scale,12,true),
    tested_lower_J_per_mol_K:fmt(demand,scale,12),unaccounted_entropy_lower_J_per_mol_K:fmt(calFloor(demand-ceiling),scale,12)};
}
function heatRect(width,r){
  const w=Math.max(242,width),a=46,b=w-17,h=147,l=n(r.input.integration_start_K),u=n(r.input.integration_end_K);
  const p=n(r.input.heat_capacity_over_R_upper),v=n(r.latest_filled_temperature_K);
  const end=Math.max(a,Math.min(b,a+(b-a)*(v-l)/(u-l)));
  let g=text(a,12,'Heat capacity / R','start');
  g+=`<rect x="${a}" y="37" width="${end-a}" height="110" fill="#e1e1e1"/>`;
  g+=line(a,h,b,h)+line(a,37,b,37,'var(--warn)')+line(a,37,end,37,'var(--data)',2)+line(end,37,end,h,'var(--data)',2);
  g+=text(a-6,41,Number(p.toPrecision(3)),'end')+text(a-6,h+4,'0','end')+text(a,h+20,l,'start')+text(b,h+20,u,'end');
  if(end>a+61&&end<b-61)g+=text(end,h+20,Number(v.toPrecision(4)));
  g+=text((a+b)/2,h+45,'Temperature in K');
  return svg(w,h+53,g,'The entropy upper bound places the available heat at the lowest temperatures, saturating the peak cap until the budget runs out.');
}
function heatView(){
  const ids=['htLo','htHi','htJ','htExtra','htPeak','htS','htErr'],demo=['2','20','7','.60','.35','5.83','.25'];
  view.innerHTML=testNav()+title('Audit a heat integral','Can the published entropy increment fit inside a finite heat budget?',label('Consistency only','amber'))+`<div class="layout">
    ${panel('Most entropy the window can carry',`<dl class="metrics compact" id="htRead"></dl><figure id="htCurve" class="art"></figure>
       <p class="decision" id="htStatus" aria-live="polite"></p><p id="htInfo"></p><dl class="facts" id="htBudget"></dl>`,'','major')}
    ${panel('Zero-field chain inputs',`<div class="inputs">${join(['Start (K)','End (K)','Exchange cap (K)','Extra energy (K)','Peak / R ≤','Increment (J/mol K)','Debit (J/mol K)'].map((t,i)=>inputBox(ids[i],t,demo[i])))}</div>
       <p class="small">Use one mole of spin halves. Give an upper bound on the peak for the whole window. Include all other contributions to the available heat in the extra energy per spin.</p>
       <div class="seg"><button id="htDemo">2 K start</button><button id="htEarly">0.4 K start</button><button id="clear">Clear</button></div>`)}
    ${panel('What the shaded rectangle means',`<p>Heat absorbed at a lower temperature adds more entropy. The most favorable possible curve spends the available heat at the lowest temperatures while respecting the peak. The shaded rectangle illustrates this construction.</p>
      <p>For a stable spin-half chain, an eight-site ground-energy calculation limits the energy available between any two temperatures. Extra interactions and background errors need separate allowances.</p>`)}
    ${panel('A diagnostic for the reported cutoff',`<p>The default values test a printed 2 K lower limit in the copper vanadate paper. Moving the lower endpoint to 0.4 K changes the conclusion. This does not tell us which integral was actually computed.</p>
       <div class="links">${source(ref.sources.vanadate[1],'Original figure')}${hintLink('vanadate','Chain result')}${note('vanadate','Heat proof')}</div>`)}
  </div>`;
  function draw(){
    const r=heatCheck(calInputs(ids));exported=r;save.disabled=!r;
    for(const id of ['htRead','htCurve','htInfo','htBudget'])$(id).textContent='';
    if(!r){$('htStatus').textContent='Use positive ordered temperatures, a positive exchange and peak, and nonnegative allowances.';return}
    const bad=r.status==='incompatible',cap=r.entropy_increment_upper_J_per_mol_K,floor=r.tested_lower_J_per_mol_K;
    $('htRead').innerHTML=metric('Ceiling',outward(cap,4,true))+metric('Tested floor',outward(floor,4))+metric('Shortfall ≥',outward(r.unaccounted_entropy_lower_J_per_mol_K,4));
    scene('htCurve',w=>heatRect(w,r));
    $('htStatus').textContent=bad?'The increment is incompatible':'The audit leaves the increment open';
    $('htInfo').textContent='All three entropy values are in J/mol K. '+(bad?'The necessary lower limit exceeds the largest allowed increment. Recheck the integration limits, baseline, subtraction and model.':'The increment passes this necessary test. A matching heat curve or total entropy has not been established.');
    $('htBudget').innerHTML=keyval('Heat available / R ≤',outward(r.maximum_heat_over_R_K,6,true)+' K')+keyval('Filled through at most',outward(r.latest_filled_temperature_K,6,true)+' K');
  }
  const assign=vals=>{ids.forEach((id,j)=>$(id).value=vals[j]||'');draw()};
  $('htDemo').onclick=()=>assign(demo);
  $('htEarly').onclick=()=>assign(['.4',...demo.slice(1)]);
  $('clear').onclick=()=>assign([]);
  return binder(draw,Object.fromEntries(ids.map(id=>[id,()=>{}])));
}

// Bulk field test. The printed thresholds, tolerances and complete
// input records remain separate, so an export can be checked offline.
function fixedPct(x,d=2){
  const [a,b='']=String(x).split('.');
  return fmt(BigInt(a+b)*100n,10n**BigInt(b.length),d)+'%';
}
function paperLink(file,name='Read the preprint'){
  return source(agentRoot+'/blob/v'+version+'/docs/'+file+'.pdf',name);
}
function plateauView(){
  const refp=ref.plateau, grid=record.research.plateau;
  const terms=['Common rung exchange','Common exchange, no transverse floor','Arbitrary singlet and triplet energies'];
  view.innerHTML=title('What can a flat magnetization curve tell us?','BPCB at 100 mK. Test how many rung pairs must be entangled if the magnetization stays small at 6.4 T.',label('Reported plateau · sensitivity'))+`<div class="layout">
    ${panel('Entangled rung pairs',`<div id="pDecision" aria-live="polite"></div><figure id="pCurve"></figure>
      <p class="small">Horizontal axis gives the response cap in percent. Vertical axis gives the guaranteed fraction in percent. The ring marks your selection.</p>`,label('Lower bound'),'major')}
    ${panel('Change the assumptions',`${select('pGroup','Rung energies',terms,0)}
      <div class="inputs">${select('pMax','Response cap',grid.caps.map(x=>fixedPct(x,1)),2)}
      ${select('pCost','Other interactions',grid.costs.map(x=>n(x)+' K per rung'),2)}</div>
      <p class="small">The response is a fraction of saturation. Other interactions are bounded by their total energy width per rung. The paper reports a plateau below 6.6 T with scatter under 0.5%. The caps here are sensitivity choices.</p>
      <dl class="facts" id="pLimit"></dl><div class="links"><button id="pLoad">Reset</button><button id="pCLI">Download CLI input</button></div>`)}
    ${panel('Why one field is enough',`<p>Imagine turning the triplet part of each rung toward the field while keeping its unknown energy. A crystal with many triplets could gain more magnetic energy than the leg bonds would cost. A small observed response limits that possibility.</p>
      <p id="pTerms"></p><div class="links">${note('plateau','Assumptions and proof')}${paperLink('plateau')}${source(refp.inputs.reference,'Magnetometer data')}</div>`)}
    ${panel('Zero field at other temperatures',`<p class="small">Separate calculation for the published example, held fixed at the 3% cap, 0.5 K allowance and common exchange with a transverse floor.</p>
      ${table(['Through','Entangled fraction'],refp.zero_field.slice(1).map(r=>[n(r.temperature_K)+' K',r.status==='open'?'Open':'≥ '+fixedPct(r.fraction)]))}
      <p class="small">Each bound concerns that temperature separately. Different rungs may contribute.</p>`)}
    </div>`;
  function draw(){
    const i=+$('pGroup').value,a=+$('pMax').value,b=+$('pCost').value;
    const row=grid.items[i][b],v=row[a];
    const input={...refp.design,leg_transverse_lower_K:i?'0':'3.38',magnetization_upper:grid.caps[a],
      rung_energy:i===2?'arbitrary-label-function':'uniform',other_width_upper_K:grid.costs[b],
      assumptions:'Equilibrium bulk ladder. Test selected magnetization and total energy width caps at 6.4 T. No confidence level assigned.'};
    const open=v.status==='open';
    $('pDecision').innerHTML=`<dl class="metrics researchMetrics">${metric('At least',open?'Open':fixedPct(v.entangled_rung_fraction_lower))}${metric('Singlet probability','≥ '+fixedPct(v.singlet_lower))}</dl>
     <p>${open?'The assumptions allow too much uncertainty for this test to decide.':'This lower bound holds at each lower field on the same isotherm and for the measured state. It excludes every mixture of independent legs.'}</p>`;
    const threshold=v.magnetization_strictly_below,width=v.total_width_strictly_below_K;
    $('pLimit').innerHTML=keyval('Response must be below',n(threshold)>0?fixedPct(threshold,3):'No sufficient cap')+
      keyval('Total width must be below',n(width)>0?flo(width,3)+' K':'No sufficient cap');
    $('pTerms').textContent='Use a spin temperature at most 0.12 K, g ≥ 2.13 and a leg exchange matrix norm at most 3.72 K. '+
       ['The unknown rung exchange is common. Mean transverse coupling must reach 3.38 K.',
        'The common rung exchange is unknown. The trial cancels the transverse correlation.',
        'The energy may depend on the entire pattern of singlets and triplets. No transverse floor is used.'][i];
    const pts=row.map((v,k)=>[100*n(grid.caps[k]),100*n(v.entangled_rung_fraction_lower)]);
    scene('pCurve',w=>plot(w,pts,a,[0,5,10,15,20,25],[0,20,40,60,80],{line:false,alt:'Horizontal axis is the response cap in percent. Vertical axis is the guaranteed entangled fraction in percent.'}));
    exported={input,selected:v,source:refp.inputs,scope:'Separate sufficient thresholds hold with the other input fixed.'};
  }
  $('pLoad').onclick=()=>{for(const [id,i] of [['pGroup',0],['pMax',2],['pCost',2]])$(id).selectedIndex=i;draw()};
  $('pCLI').onclick=()=>download(exported.input,'plateau.json');
  return binder(draw,{pGroup(){},pMax(){},pCost(){}});
}

function shapeView(){
  const base=record.research.shapes;
  const inputs=[['sTemp','Temperature cap (K)','temperature_upper_K'],['sExchange','Leg ceiling (meV)','leg_exchange_upper_meV'],
    ['sE','Even edge (meV)','even_edge_meV'],['sO','Odd edge (meV)','odd_edge_meV'],
    ['sEven','Even low / retained','even_low_to_retained_upper'],['sOdd','Odd low / retained','odd_low_to_retained_upper'],
    ['sError','First moment allowance','relative_moment_allowance']];
  view.innerHTML=title('Two spectra, separate scales','Can every spin on one leg be prepared independently of the other leg, apart from shared randomness?',label('DIMPY · design'))+testNav()+`<div class="layout">
    ${panel('Low-energy limits',`<div class="inputs">${join(inputs.map(([id,k,j])=>inputBox(id,k,base[j])))}</div>
     <p class="small">Enter ratios as decimals. In each channel divide all weight below the edge by the retained weight at or above it. The retained even signal must be positive.</p>
     <div class="links"><button id="sCold">0.10 K design</button><button id="sWarm">1.50 K design</button><button id="sCLI">Download CLI input</button></div>`)}
    ${panel('Test of independent legs',`<div id="sOutput" aria-live="polite"></div><p class="small">A strict excess is required. The test uses a whole reciprocal period of a bulk ladder, the three spin directions and the positive part of −cos(q). For a finite ring use the CLI with its circumference.</p>`)}
    ${panel('What can be left out?',`<p>Each channel may have its own gain. Signal missed above the edge can only help. Include every possible low-energy contribution, even elastic scattering. Keep the relative response across energy and momentum within each channel.</p>
      <p>The even first moment is tied to the mean leg correlation. Allow explicitly for any defect in this relation. The rung exchange cancels from the ideal identity.</p>
      <div class="links">${note('plateau','Measurement contract')}${paperLink('plateau')}</div>`)}
    ${panel('What was measured?',`<p>At 1.5 K the processed even channel contains a residual artifact. The separate 100 mK fit describes a sharp mode. Neither bounds both low-energy ratios at the same temperature.</p><p>These numbers describe an experiment to run. The existing peak summary admits an independent-leg state.</p>
      <div class="links"><a class="external" href="#limits">Inspect the alternative</a>${source('https://arxiv.org/pdf/1306.1671#page=4','Published channels')}</div>`)}
  </div>`;
  function draw(){
    exported=null; save.disabled=$('sCLI').disabled=true;
    const v=inputs.map(([id])=>$(id).value.trim());
    const q=v.map(decimal),[t,j,e,o,a,b,err]=q;
    const bad=msg=>{$('sOutput').innerHTML=`<h3 class="decision">Unresolved</h3><p>${msg}</p>`};
    if(q.some(x=>x===null||x<0n)||!t||!j||!e||!o||err>=unit)
      return bad('Supply both low-weight limits, positive energy and temperature values, and a moment allowance smaller than one.');
    const f=thermalFloor(o,t),fe=thermalFloor(e,t),rn=f*unit,rd=filterUnit*(unit+b);
    let lo=0n,hi=10n**14n+1n;
    while(hi-lo>1n){const mid=(lo+hi)/2n;if(mid*mid<=fe*10n**18n)lo=mid;else hi=mid}
    const pi=314159265358979n,cd=4n*pi,cn=pi+4n*10n**14n;
    const ln=(unit-err)*e*lo,ld=unit*(unit+a)*10n**14n;
    const un=j*cn*(rn+rd),ud=unit*cd*rn;
    const yes=ln*ud>un*ld;
    const limit=fmt(ln*ud*(unit+a)-un*ld*unit,un*ld*unit,14).replace('−','-');
    const selected={status:yes?'independent legs excluded':'open',odd_filter_lower:fmt(rn,rd,14),
      even_energy_after_error_lower_meV:fmt(ln,ld,14),leg_ceiling_upper_meV:ud?fmt(un,ud,14,true):null,
      even_ratio_strictly_below:limit};
    const input={...base};inputs.forEach(([id,k,key],i)=>input[key]=v[i]);
    $('sOutput').innerHTML=`<h3 class="decision">${yes?'Independent legs excluded':'Open'}</h3>
      <dl class="facts">${keyval('Even energy after allowance','≥ '+fmt(ln,ld,6)+' meV')}
       ${keyval('Independent-leg ceiling',ud?'≤ '+fmt(un,ud,6,true)+' meV':'Unbounded')}
       ${keyval('Even ratio must be below',n(limit)>0?fmt(ln*ud*(unit+a)-un*ld*unit,un*ld*unit,6):'No sufficient cap')}</dl>
       <p>${yes?'If these limits hold for an equilibrium spin state, arbitrarily entangled legs linked only by classical correlations cannot explain the data.':'This test cannot rule out the full class. An open result gives no preparation of the sample.'}</p>`;
    exported={input,selected};save.disabled=$('sCLI').disabled=false;
  }
  for(const [id,t] of [['sCold','.10'],['sWarm','1.5']])$(id).onclick=()=>{for(const [k,,p] of inputs)$(k).value=base[p];$('sTemp').value=t;draw()};
  $('sCLI').onclick=()=>download(exported.input,'shapes.json');
  return binder(draw,Object.fromEntries(inputs.map(([id])=>[id,()=>{}])));
}

function countDisplay(v,empty='—'){
  if(v===null)return empty;
  const s=String(v);
  return s.length>16?'Over 10^'+(s.length-1):s.replace(/\B(?=(\d{3})+(?!\d))/g,',');
}
function intervalWeight(cost,sites,digits=14){
  const p=s=>{const [a,b='']=s.split('.');return BigInt(a+b.padEnd(24,'0'))};
  const scale=10n**24n;
  const remaining=scale-p(cost.boundary_sum_upper)-p(cost.tail_upper)
    -BigInt(sites-1-2*cost.edge_count_each_end)*p(cost.cost_per_interior_edge_upper);
  return {forced:remaining>0n,weight:fmt(remaining>0n?remaining:0n,scale,digits)};
}
function isingView(){
  const study=ref.ising, grid=study.inputs.temperatures_K;
  const sizes=[48,100,1000,10000,100000,1000000];
  view.innerHTML=title('CoNb₂O₆','Keep a specified interval of spins and discard the rest. Is there any way to prepare the interval by mixing states split across different cuts?',tagModel)+`<div class="layout">
    ${panel('The reduced interval',`<div id="iAnswer" aria-live="polite"></div><figure id="iDiagram"></figure>
      <p class="small" id="iCaption"></p>`,label('Ising chain'),'major')}
    ${panel('Choose a reference',`<div class="inputs">${select('iField','Applied field',['6.5 T','8 T'],1)}
      ${select('iTemp','Spin temperature',grid.map(t=>n(t)+' K'),grid.indexOf('0.35'))}</div>
      ${select('iSize','Interval length',sizes.map(k=>countDisplay(k)+' spins'),4)}
      <div class="links"><button id="iCold">0.35 K</button><button id="iWarm">7 K</button><button id="iHot">8 K</button></div>
      <p id="iScope"></p><p class="small">The experiment measured heat capacity. The bounds apply to the ideal equilibrium chain across both printed parameter conventions. Other exchanges are known.</p>`)}
    ${panel('Three different questions',`<dl class="facts" id="iLengths"></dl>
      <p class="small">The first bound uses only two local means. The second constructs a different state matching those means. The third uses the full thermal model. A gap between them is unresolved.</p>
      <div class="links"><a href="#interval" class="external">Test the means</a>${note('interval','Bound definitions')}</div>`)}
    ${panel('Which pairs survive?',`<div id="iPairs"></div><p class="small">Distances count bonds. A positive margin proves pair entanglement. A nonpositive upper endpoint proves separability. The spatial monotonicity proof covers the more distant pairs.</p>
      <div class="links">${paperLink('interval')}${source(study.inputs.source,'Heat capacity')}${source(study.inputs.refinement,'Further interactions')}</div>`)}
    </div>`;
  function draw(){
    const f=+$('iField').value,j=+$('iTemp').value,sites=sizes[+$('iSize').value];
    const row=study.model_results[f*grid.length+j], t=n(grid[j]);
    const w=intervalWeight(row.cost,sites,12), pair=row.pair_test;
    const upper=row.biseparable_from&&BigInt(row.biseparable_from)<=BigInt(sites);
    const status=w.forced?'genuinely entangled':upper?'biseparable':'open';
    $('iAnswer').innerHTML=`<h3 class="decision">${w.forced?'Genuinely entangled':upper?'Biseparable':'Open'}</h3>
       <dl class="metrics researchMetrics">${metric('Spins kept',countDisplay(sites))}${metric('Genuine weight at least',w.forced?fixedPct(w.weight):'0%')}</dl>
       <p>${w.forced?'Every pure ensemble needs some states that cannot split anywhere.':upper?'A mixture can separate a different single spin in each term.':'Neither bound decides genuine entanglement at this length.'}
       ${pair.at_one==='entangled'?'Every fixed split still cuts an entangled pair.':pair.at_one==='separable'?'All pair reductions are separable.':'Nearest neighbors are unresolved over this parameter range.'}</p>`;
    scene('iDiagram',width=>{
      const W=Math.max(230,Math.floor(width)),N=12,x=k=>16+k*(W-32)/(N-1);
      let z='';
      const frames=upper?[3,8]:[-1];
      for(const [i,cut] of frames.entries()){
        const y=18+i*39;
        z+=line(x(0),y,x(N-1),y,'#777',1);
        for(let k=0;k<N;k++)z+=dot(x(k),y,3,k===cut?'#777':'#161616');
        if(upper||w.forced)for(let [l,r] of cut<0?[[0,N-1]]:[[0,cut-1],[cut,cut],[cut+1,N-1]]){
          z+=`<rect x="${x(l)-7}" y="${y-12}" width="${x(r)-x(l)+14}" height="24" fill="none" stroke="#222" stroke-width="1" ${cut>=0&&l!==r?'stroke-dasharray="3 3"':''}/>`;
        }
      }
      return svg(W,upper?76:38,z,upper?'Two terms isolating different spins. The rest may remain jointly entangled.':'A sample of consecutive sites. A border means genuine entanglement required.');
    });
    $('iCaption').textContent=upper?'Schematic of two mixture terms. Only the isolated spin must separate. The regions on its left and right may share entanglement.':'Schematic of consecutive sites. A solid enclosure means genuine entanglement is required.';
    $('iScope').textContent=t<.45?'This temperature is below the measured range.':t<=1&&f?'Low-temperature glassy response complicates the comparison above 7 T.':'These are predictions at the selected field, with no measured bound on model error.';
    const through=row.through==='0'?'None here':countDisplay(row.from_sites)+' to '+countDisplay(row.through,'all longer intervals');
    $('iLengths').innerHTML=keyval('Certified lengths',through)+keyval('Compatible block size',countDisplay(row.blocks_suffice,'No construction'))+
      keyval('Biseparable from',countDisplay(row.biseparable_from,'No upper bound'));
    $('iPairs').innerHTML=table(['Distance','Pair','Margin'],['at_one','at_two','at_three'].map((k,i)=>{
      const [a,b]=pair.margins[i];return [String(i+1),pair[k],fmt(BigInt(a.replace('.','')),10n**12n,5)+' to '+fmt(BigInt(b.replace('.','')),10n**12n,5,true)];
    }))+`<p>From three steps onward the result is ${pair.from_three}.</p>`;
    exported={...row,interval_sites:sites,genuine_weight_lower:w.weight,status,temperature_label:grid[j]+' K'};
  }
  for(const [id,t] of [['iCold','0.35'],['iWarm','7'],['iHot','8']])$(id).onclick=()=>{
     $('iTemp').selectedIndex=grid.indexOf(t);draw();
  };
  return binder(draw,{iField(){},iTemp(){},iSize(){}});
}

function intervalView(){
  const [means,modes]=record.research.trials, sizes=[32,64,100,150,200,224,225,1000,10000];
  view.innerHTML=title('How many spins do two numbers force?','A stationary chain of spin halves. No assumption of thermal equilibrium or Ising dynamics.',label('Measurement design'))+testNav()+`<div class="layout">
    ${panel('Inputs for a specified interval',`${select('wType','Measurement',['Two Pauli averages','One 25-site binary probe'],0)}
      <div id="wMeanBox">${select('wXX','Nearest-neighbor XX lower limit',means.map(r=>r.input.xx_lower),3)}<p>Polarization Z must be at least 0.88207 simultaneously. Both axes use Pauli units. The test ratio is fixed at 0.655.</p></div>
      <div id="wModeBox" hidden>${select('wMiss','Minus outcomes in one million trials',modes.map(r=>String(r.input.misses)),1)}
       <p>Predeclare the translated 25-site probe, 95% detection floor, 10⁻⁷ additive allowance and 0.75 betting fraction. Statistical risk is at most exp(−5).</p></div>
      ${select('wSize','Spins kept',sizes.map(k=>countDisplay(k)+' spins'),2)}
      <div class="links"><button id="wCLI">Download CLI input</button></div>`)}
    ${panel('What every decomposition needs',`<div aria-live="polite" id="wResult"></div><dl class="facts" id="wLengths"></dl><p id="wOther"></p>`)}
    ${panel('The state being tested',`<p id="wTarget"></p><p>Genuine weight is the minimum fraction in a pure-state ensemble that must remain entangled across every split. The splits can change between terms.</p>
      <div class="links">${paperLink('interval')}${note('interval','Input contract')}</div>`)}
    ${panel('What would settle it?',`<p>A common calibration must cover both static lower limits. The binary option needs coherent control of 25 sites and an independently checked error model. These are hypothetical readings.</p>
     <p>Download an input to inspect every edge of the proof or to test other limits with the Python checker.</p><a class="external" href="#ising">Compare with the thermal predictions</a>`)}
    </div>`;
  function draw(){
    const mode=+$('wType').value===1,rec=mode?modes[+$('wMiss').value]:means[+$('wXX').value],sites=sizes[+$('wSize').value];
    $('wMeanBox').hidden=mode;$('wModeBox').hidden=!mode;
    const hasPlan=rec.plan.frame_sites!==undefined, result=hasPlan?intervalWeight(rec.plan,sites):null;
    const status=hasPlan?(result.forced?'genuinely entangled':'open'):rec.status;
    const input={...rec.input,interval_sites:sites};
    const selected={interval_sites:sites,status};
    if(hasPlan)selected.genuine_weight_lower=result.weight;
    $('wResult').innerHTML=`<h3 class="decision">${status.charAt(0).toUpperCase()+status.slice(1)}</h3>
      <dl class="metrics researchMetrics">${metric('Genuine weight at least',hasPlan?fixedPct(result.weight):'Withheld')}${metric('Sites',countDisplay(sites))}</dl>`;
    $('wLengths').innerHTML=hasPlan?keyval('Certified from 32 through',rec.plan.certified_through?countDisplay(rec.plan.certified_through):'No length here'):'';
    $('wOther').textContent=mode?'Upper bound on the ideal minus probability is '+rec.negative_probability_upper+'.':
      rec.compatibility?.block?'A different preparation in blocks of '+countDisplay(rec.compatibility.block)+' sites can satisfy both floors. No longer interval in that preparation requires genuine entanglement.':
      'No certificate is issued. Check simultaneous calibration and feasibility before drawing a conclusion.';
    $('wTarget').textContent=mode?'The result concerns the average of the input states conditional on the history used for calibration. It cannot be assigned to every hidden preparation.':
      'Keep the chosen interval of a stationary chain. Trace out all other spins. Test every way of preparing that reduced state, including decompositions that cannot extend to the full chain.';
    exported={input,selected,compatibility:rec.compatibility,plan:rec.plan,target:rec.target};
  }
  $('wCLI').onclick=()=>download(exported.input,'interval-input.json');
  return binder(draw,{wType(){},wXX(){},wMiss(){},wSize(){}});
}

function guide(){
  exported={...ref};
  view.innerHTML=title('Reading the evidence','The same experiment can constrain a model while leaving a direct test open.')+`<div class="layout">
    ${panel('What “required” means',`<p>Imagine writing the state of a crystal as a random choice of products of smaller quantum states. Within one product, each independent group of spins is a <strong>factor</strong>. The groups can change with every choice.</p>
      <p>A positive lower bound means every such explanation needs some weight on the specified structure. It need not occur at the same location each time. The length is a minimum span of one group, not a correlation decay length.</p>${note('geometry')}<div class="readNav"><a href="#swaps">Two hidden thresholds <span>Change the temperature</span></a><a href="#limits">Identical spectra <span>What a probe can miss</span></a><a href="#probe">Optimize a probe <span>Constructed control</span></a></div>`)}
    ${panel('Thirteen materials',`<div class="readNav"><a href="#plateau">BPCB <span>One magnetization bound</span></a><a href="#ising">CoNb₂O₆ <span>Entanglement inside an interval</span></a><a href="#shapes">DIMPY <span>Two separately normalized spectra</span></a><a href="#interval">Reduced intervals <span>Two means or a binary probe</span></a><a href="#yb">Yb₂Be₂SiO₇ <span>Loss and return on orthogonal bonds</span></a><a href="#revival">Same physical pairs <span>Match both ends of a field sweep</span></a><a href="#line-scan">Copper nitrate <span>Check the 68-point scan</span></a><a href="#both-sides">Both sides <span>How many spins per chain?</span></a><a href="#dimpy">DIMPY <span>Ladder length and magnetic work</span></a><a href="#pair-map">DIMPY pairs <span>Every separation in zero field</span></a><a href="#thermal">DIMPY in a field <span>Visibility and warm separation</span></a><a href="#nuclei">Diamond <span>Nuclear geometry and field tests</span></a><a href="#germanium">Germanium <span>Side pairs and diagonals</span></a><a href="#kybse2">KYbSe₂ <span>Diameter on a triangular layer</span></a><a href="#levels">RbYbSe₂ and KYbSe₂ <span>Higher levels and entropy</span></a><a href="#vanadate">BaNa₂Cu(VO₄)₂ <span>Changes on rotating chains</span></a><a href="#kcuf3">KCuF₃ <span>Size from a neutron peak</span></a><a href="#bpcb">BPCB <span>Four spins in a field</span></a><a href="#copper">Copper nitrate <span>Dimer pairs across temperature</span></a><a href="#cftd">CFTD <span>Branching in two dimensions</span></a><a href="#sr2cuo3">Sr₂CuO₃ <span>Fluctuating spin occupancy</span></a></div>`)}
    ${panel('Kinds of evidence',`<p><strong>Model bound</strong> uses measured parameter ranges and the stated equilibrium spin Hamiltonian. A real crystal may have omitted interactions.</p>
      <p><strong>Fit sensitivity</strong> uses an experimentally fitted observable with a specified total error cap. That cap is a hypothesis unless independently calibrated.</p>
      <p><strong>Direct test</strong> takes a measured interval as input. An unresolved result does not demonstrate separability. Temperature samples between published conditions are model calculations.</p>`)}
    ${panel('Reproduce the result',`<p>Download a record for the open view or run the source release. Where an export includes an input object, save that object separately for the Python checker. The atlas is a local snapshot. All calculations with your entries stay on this device.</p><div class="links">${note('evidence','Sources')}${note('numerics','Numerics')}${source(agentRoot+'/releases','Download')}</div>`)}
    </div>`;
  return ()=>{};
}

let redraw=()=>{};
function navigate(){
  const page=location.hash.slice(1);
  route=[...materialRoutes,...testRoutes,'swaps','limits','probe','guide'].includes(page)?page:'dimpy';
  save.disabled=false;
  const atlas=materialRoutes.includes(route), section=atlas?'atlas':testRoutes.includes(route)?'test':'guide';
  $('trail').textContent=atlas?'Materials atlas':testRoutes.includes(route)?'Measurement test':'Guide';
  $('materials').hidden=!atlas;
  for(const a of document.querySelectorAll('nav a')){
    if(a.getAttribute('href')==='#'+(related[route]||route)||a.dataset.section===section)a.setAttribute('aria-current','page');
    else a.removeAttribute('aria-current');
  }
  try{
    if(!ref)throw new Error('No local records');
    redraw=({plateau:plateauView,ising:isingView,interval:intervalView,shapes:shapeView,yb:ybView,revival:revivalView,'one-axis':axisView,'phase-pair':phaseView,'both-sides':cutView,'line-scan':lineScan,'pair-map':pairMap,thermal,levels:levelView,vanadate,entropy:entropyView,heat:heatView,series:cuSeries,change:changeView,'pair-heat':heatPair,dimpy,diamond,germanium,routing,order:orderView,cycle:cycleView,shots:shotView,nuclei,nitrogen,gradient,blind,echo,sweep,bridges,quartet,tags,sr2cuo3,swaps,repeat,limits:limitView,probe:probeView,kybse2:()=>peak("kybse2"),kcuf3:()=>peak("kcuf3"),bpcb,copper,cftd:net,scans,test,fisher,plaquette,guide})[route]();
    document.title='Quantum Ruler · '+view.querySelector('h1').textContent;
  }catch(err){
    save.disabled=true;redraw=()=>{};
    exported=null;
    view.innerHTML='<h1>Could not open this view</h1><p>Keep the atlas files together or use the standalone release. The source release also includes the full JSON report.</p>';
    console.error(err);
  }
  window.scrollTo(0,0);
}
function download(recordToSave,name){
  const blob=new Blob([JSON.stringify(recordToSave,null,2)],{type:'application/json'});
  const a=document.createElement('a');
  a.href=URL.createObjectURL(blob);a.download=name;a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),2000);
}
save.onclick=()=>{
  if(exported)download({instrument:'Quantum Ruler '+version,view:route,record:exported},'quantum-ruler-'+route+'.json')
};
window.addEventListener('hashchange',navigate);
window.addEventListener('resize',()=>requestAnimationFrame(redraw));
navigate();
