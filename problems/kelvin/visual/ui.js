const $=s=>document.querySelector(s), all=s=>document.querySelectorAll(s);
const payload=JSON.parse($('#payload').textContent);
dataInit(payload);
const scene=new Studio($('#atlas'));
const cfg={tab:'geometry',view:'eight',bits:'00010000',spread:.16,cut:0,wire:false,curved:true,stack:'crossed',blueOnly:false,w:2,start:0,selected:-1,phase:.16,amplitude:.14,playing:false,az:-.63,el:.42,zoom:1,near:false};
const glyphs={
 eight:'M12 2 3 7v10l9 5 9-5V7L12 2Zm-9 5 9 5 9-5m-9 5v10M7.5 4.5l9 5v10M7.5 19.5v-10l9-5M3 12l9 5 9-5',
 shell:'m12 1 6 3v5l5 3-5 3v5l-6 3-6-3v-5l-5-3 5-3V4l6-3ZM6 9l6-3 6 3v6l-6 3-6-3V9Zm6-8v5m0 12v5M6 4l6 2 6-2M6 20l6-2 6 2',
 one:'M12 2 20 6l2 8-5 7H7l-5-7 2-8 8-4Zm-8 4 5 3h6l5-3M9 9l-2 6 5 3 5-3-2-6M7 15l-5-1m20 0-5 1m-5 3-5 3m10 0-5-3',
 long:'m9 2 10 2 3 8-5 8-6 2-9-4V9l7-7Zm-7 7 7 2 6-6 4-1M9 2l6 3m-6 6 2 6 6 3M2 18l9-1 6-6 5 1m-5-1-2-6',
 bcc:'m8 2 9 2 5 7-3 7-8 4-8-5-1-8 6-7Zm0 0 3 7-1 7 9 2m-17-9h9l6-5m-7 12-7 1m8 5-1-6',
 ST:'m3 6 9-4 9 4-9 4-9-4Zm0 6 9 4 9-4M3 18l9 4 9-4M3 6v12m18-12v12M12 10v12',
 wheels:'M9.3 2h5.4l4.6 2.7L22 9.3v5.4l-2.7 4.6-4.6 2.7H9.3l-4.6-2.7L2 14.7V9.3l2.7-4.6Z M6.6 12l2.7-4.7h5.4l2.7 4.7-2.7 4.7H9.3Z M9.3 2v5.3m5.4 0V2m2.7 10L22 9.3M17.4 12l4.6 2.7M14.7 22v-5.3m-5.4 0V22M6.6 12 2 14.7M6.6 12 2 9.3',
 T:'m12 2 10 17H2L12 2ZM7 10.5h10L12 19l-5-8.5Z',
 Tt:'m2 5 10 15L22 5H2Zm0 14L12 4l10 15H2Z',
 play:'M6 4v16l13-8Z',pause:'M8 5v14m8-14v14',
 book:'M12 7C9 5 6 4 2 5v14c4-1 7 0 10 2 3-2 6-3 10-2V5c-4-1-7 0-10 2Zm0 0v14'
};
const logo=(k)=>'<svg aria-hidden="true" viewBox="0 0 24 24"><path d="'+glyphs[k]+'"/></svg>';
const labels={S:'Weaire–Phelan',bcc:'Kelvin',ST:'Mixed layers',T:'Triangle layers',Tt:'Reversed layers'};
const strips={parallel:'Parallel',crossed:'Crossed'};
const isStrip=()=>cfg.tab==='stacks'&&cfg.stack in strips;
const estimate=k=>k==='S'?5.288370813766873:payload[k].S;
const waves=payload.S.waves;
const choices=(type,entries)=>'<div class="choices">'+entries.map(([k,n])=>'<button data-'+type+'="'+k+'" aria-pressed="'+(cfg[type]==k)+'" class="'+(cfg[type]==k?'current':'')+'">'+logo(k==='S'?'eight':k)+n+'</button>').join('')+'</div>';
const group=(title,content)=>'<div class="group">'+(title?'<h3>'+title+'</h3>':'')+content+'</div>';
const splitButtons=(left,right,key,flag)=>'<div class="segment"><button data-'+key+'="0" class="'+(!flag?'current':'')+'" aria-pressed="'+!flag+'">'+left+'</button><button data-'+key+'="1" class="'+(flag?'current':'')+'" aria-pressed="'+flag+'">'+right+'</button></div>';
const figure=(val,label)=>'<div class="figure"><b>'+val+'</b><span>'+label+'</span></div>';
function stackSettings(){
  const buttons=Object.entries(strips).map(([k,label])=>{
    const active=k===cfg.stack;
    return '<button id="stack-'+k+'" data-stack="'+k+'" class="'+(active?'current':'')+'" aria-pressed="'+active+'">'+label+'</button>';
  }).join('');
  $('#settings').innerHTML=group('30-cell comparison','<div class="segment">'+buttons+'</div>'+
    (isStrip()?'<label class="switch">15-face cells only<input type="checkbox" id="blueOnly"><i></i></label>':''))+
    group('388-cell comparison',choices('stack',[['wheels','Dodecagon turns']]))+
    group('Numerical estimates',choices('stack',Object.entries(labels)));
  if(isStrip()){
    const toggle=$('#blueOnly');
    toggle.checked=cfg.blueOnly;
    toggle.onchange=()=>{
      cfg.blueOnly=toggle.checked;cfg.selected=-1;
      scene.build(payload[cfg.stack],cfg);showData();paint(true);
    };
  }
}
function stripIntro(data){
  const count=data.faces.filter(([i,j,t,n])=>n===6&&data.byCell[i].length===15&&data.byCell[j].length===15).length;
  $('#name').textContent=strips[cfg.stack]+' strips';
  $('#lede').textContent=(cfg.stack==='parallel'?'Two 15-cell repeats. ':'One 30-cell repeat. ')+
    'Both foams have 180 pentagonal walls and 22 hexagonal walls.';
  $('#mLabel').textContent='Hexagons joining blue cells';
  $('#mValue').textContent=String(count*data.lifts.length/data.sites.length);
}
function stripReadout(){
  // Integer endpoints in trillionths, rounded outwards from the second integration.
  const area=x=>(x/1e12).toFixed(12);
  const p=payload.parallel.bounds,c=payload.crossed.bounds;
  const rows=Object.entries(strips).map(([k,label])=>
    '<tr class="'+(cfg.stack===k?'active':'')+'"><th scope="row">'+label+'</th><td>['+
    payload[k].bounds.map(area).join(', ')+']</td></tr>').join('');
  return '<table class="areas"><caption>Certified mean full area per cell</caption>'+rows+'</table>'+
    '<div><h3>Two fewer contacts</h3><p>Counting across repeats, the blue 15-face cells share four hexagons in parallel strips and two in crossed strips. Crossing saves '+
    area(p[0]-c[1])+' to '+area(p[1]-c[0])+' per cell. Both foams use more area than Weaire–Phelan.</p></div>';
}
function chart(){
  let h='<svg viewBox="0 0 460 98" role="img" aria-label="The lowest measured mode cost falls from 1.06346 at two blocks to 0.03317 at twelve blocks">';
  const X=p=>36+(p-2)*40, Y=t=>73-t*58;
  for(let t of [0,.5,1]){
    h+='<path d="M32 '+Y(t)+'h410" stroke="#dbe6e3"/><text x="23" y="'+(Y(t)+4)+'" text-anchor="end" fill="#536a67" font-size="11">'+t+'</text>'
  }
  h+='<polyline points="'+waves.slice(0,6).map(w=>X(w.period)+','+Y(w.value)).join(' ')+'" stroke="#156979" stroke-width="2" fill="none"/>';
  waves.slice(0,6).forEach((w,i)=>{
    let x=X(w.period),y=Y(w.value);
    h+='<g data-tune="'+i+'"><circle cx="'+x+'" cy="'+y+'" r="'+(cfg.w==i?5.5:3.5)+'" fill="'+(cfg.w==i?'#156979':'white')+'" stroke="#156979" stroke-width="1.5"/><text text-anchor="middle" fill="#405654" x="'+x+'" y="92" font-size="12">'+w.period+'</text><rect x="'+(x-15)+'" width="30" height="98" fill="transparent"/></g>';
  });
  return '<div class="chart">'+h+'</svg></div>'
}
function showData(){
  const s=cfg,c=scene.a.cells;
  let d={};
  c.forEach(v=>d[v.degree]=(d[v.degree]||0)+1);
  $('#key').innerHTML='<h3>Cells in the model</h3>'+Object.entries(d).map(([k,n])=>'<div class="keyRow"><span class="dot" style="--swatch:rgb('+cellRGB[k].map(x=>Math.round(x*255))+')"></span>'+k+' faces<b>'+n+'</b></div>').join('')+'<p>Color identifies the number of faces on each cell.</p>';
  const item=c[s.selected];
  $('#hint').textContent=item?'Cell '+item.number+(item.layer?' · Layer '+item.layer:'')+' selected · click again to clear':'Drag to rotate · scroll to zoom · select a cell';
  if(item){
    let h={};item.polys.forEach(p=>h[p.n]=(h[p.n]||0)+1);
    let copy='Each face is shared with another cell. Exactly three interfaces meet along a foam edge.';
    if(isStrip()){
      const n=item.polys.filter(p=>payload[s.stack].byCell[p.other].length===15).length;
      copy='This cell has '+n+' blue '+(n===1?'neighbor':'neighbors')+', counting across repeats.';
    }
    $('#readout').innerHTML='<div class="kpis">'+figure(item.number,'Cell')+figure(item.degree,'Faces')+figure(item.degree*3-6,'Edges')+figure(2*item.degree-4,'Vertices')+'</div><div><h3>'+Object.entries(h).map(([j,w])=>w+' '+({4:'quadrilaterals',5:'pentagons',6:'hexagons'})[j]).join(' and ')+'</h3><p>'+copy+'</p><button class="textbutton" id="clear">Clear selection</button></div>';
    $('#clear').onclick=()=>{cfg.selected=-1;showData();paint()};return;
  }
  if(isStrip()){
    $('#readout').innerHTML=stripReadout();
  }else if(s.tab==='layers'){
    const defects=[...s.bits].filter(x=>x==='1').length,charge=.146*defects/c.length;
    $('#readout').innerHTML='<div class="kpis">'+figure(c.length,'Cells')+figure(defects,'Defects')+figure((5.29695057802+charge).toFixed(6),'Area floor, rounded')+'</div><div><h3>A cost for every defect</h3><p>Each missing site costs at least 0.146 in total full area for this construction, for any repeat length. The relaxed foams in Stacks use different walls.</p></div>';
  }else if(s.tab==='geometry'){
    const one=s.view==='one'||s.view==='long';
    const vc=one?c[0].degree:0;
    const facts=one?figure(vc,'Faces')+figure(3*vc-6,'Edges')+figure(2*vc-4,'Vertices'):
      s.view==='shell'?figure(1,'Center')+figure(12,'Neighbors')+figure(1,'Volume each'):figure(8,'Cells')+figure(54,'Interfaces')+figure(46,'Junctions');
    const title=one?(vc===12?'Twelve pentagons':'Two hexagons and twelve pentagons'):s.view==='shell'?'A closed ring of neighbors':'One cubic repeat';
    const copy=one?'Both shapes have unit volume. The area figure above averages the two shapes in their 1 to 3 frequency.':s.view==='shell'?'A 12-faced cell touches only 14-faced cells. Cut into the group to reveal its center.':'Two cells have 12 faces and six have 14. Shared walls count twice in the mean full area.';
    $('#readout').innerHTML='<div class="kpis">'+facts+'</div><div><h3>'+title+'</h3><p>'+copy+'</p></div>';
  } else if(s.tab==='motion'){
    if(waves[s.w].period>12){
      $('#readout').innerHTML='<div><h3>One complete wave</h3><p>The highlighted window shows four consecutive blocks. The curve tracks one vertex in each block.</p></div><div class="chart" id="envelope"></div>';
      overview();return;
    }
    $('#readout').innerHTML='<div><h3>Mode cost by wavelength</h3><p>Horizontal axis in eight-cell blocks. Longer waves cost less area. The cost stays positive in the quadratic model.</p></div>'+chart();
    all('.chart [data-tune]').forEach(b=>b.onclick=()=>tune(+b.dataset.tune));
  }else{
    const k=s.stack,delta=estimate(k)-estimate('S');
    $('#readout').innerHTML='<div class="kpis">'+figure(c.length,'Cells')+figure((delta>0?'+':'')+delta.toFixed(6),'Area vs. Weaire–Phelan')+'</div><div><h3>'+({S:'All square strips',bcc:'Body-centered lattice',ST:'One square and one triangle strip',T:'All triangle strips',Tt:'Two triangle strips with opposite registration'})[k]+'</h3><p>These estimates use the same quadratic film model, with a relaxed lattice and individual volume constraints.</p></div>'
  }
}
function evidence(){
  const h=cfg.near;
  $('#settings').innerHTML=group('Area scale',splitButtons('Full gap','Close-up','near',h))+group('Convention','<p>Unit volume per cell. Each internal interface contributes one copy to each neighboring cell.</p>');
  $('#proof').innerHTML='<h1>The gap that remains</h1><p>The optimum lies above <strong>5.180253</strong> and at most <strong>5.288338993087124</strong>. A different foam could still do better. The threshold is just under nine millionths below this construction.</p><div class="scale">'+ruler(h)+'</div><button data-near="'+(h?0:1)+'" class="bordered">'+(h?'Show the full interval':'Magnify the last digits')+'</button>'+clockSection()+frequencySection()+'<h2>What the calculations establish</h2>'+
    [
      ['An upper bound from one construction','The geometry view samples 9,936 curved polynomial patches, with a finer mesh near the ends of the junctions. The verifier checks their shared edges, the orientation of both sides, exact unit volumes and the integrated area. One verifier encloses the area in [5.288338993087122270, 5.288338993087124766]. A separate integration gives [5.288338993087123494677276, 5.288338993087123494677277]. Both intervals describe this partition alone.','investigations/refinement/refinement.pdf'],
      ['How far do the junctions have to move?','With the labelled triple curves fixed, changing the films spanning them cannot lower the full area below 5.288338907786260. The area stays above 5.28833 if each matched curve moves by at most 0.0001 and grows by at most half its original length. See the precise filling and localization assumptions.','investigations/refinement/junctions.py'],
      ['Can new contacts help?','Even if contacts change, the area stays at or above 5.288332123409 if all points, up to a set of density zero, stay within 0.00001 of their assigned reference chamber. Each label may receive at most one unit of volume. There is no restriction on the length of new junctions.','investigations/tubes/tubes.pdf'],
      ['A lower bound for arbitrary partitions','At each point, give more weight to nearby cells using a Gaussian. A theorem for Gaussian partitions bounds the local cost. Integrating over all centers and comparing each cell to a ball gives a bound above 5.09111. Changing the rates as time passes raises the bound above 5.17881. Changing the sampling law as well gives 5.180206 after paying the surface cost. The cost of fitting all the cells together raises the result above 5.180253. Distant disconnected pieces are allowed.','investigations/gaussian/gaussian.pdf · investigations/transportclock/transport.pdf · investigations/transportclock/radialmap.pdf · investigations/assignment/assignment.pdf · investigations/layercheck/README.md'],
      ['What happens in high dimensions?','As the dimension grows, the least area divided by that of a ball of the same volume tends to the square root of two. This holds even without repeating the cells. It says how the ratio behaves in the limit and leaves the exact three-dimensional value open.','investigations/gaussian/gaussian.pdf'],
      ['An independent obstruction using directions','Transport each chamber to a ball. At a shared wall two ideal ball vectors would point in opposite directions, but their axes would agree. A Fourier inequality measures how much the axes and lengths must depart from this ideal. The resulting bound also covers cells with distant pieces.','investigations/stronger/tensor.pdf · investigations/stronger/prices.pdf · investigations/cubic/cubic.pdf'],
      ['An exact test on finite clusters','Each finite cluster must pay for its exposed boundary as well as its shared walls. A failed allocation of those areas identifies a finite counterexample. The converse also holds. The current bound rules out isolated clusters of up to 19,683 chambers of volume at most one at 5.288339 or less. It places no such cutoff on periodic tilings.','paper/tex/finiteclusters.tex · investigations/gaussian/outside.pdf'],
      ['How crossing two strips saves area','Switch between Parallel and Crossed in Stacks. Both contain the same numbers of cells of each type. The crossed arrangement has two fewer contacts between 15-faced cells and saves more than 0.00130583 per cell in these constructions. Both remain above Weaire–Phelan.','investigations/challengers/second.py'],
      ['Area from the edges of a film','The edge geometry and pressure bound the three face areas. A disk estimate also controls the interior curvature from edge derivatives. The tests assume a nearby stationary solution with the specified regularity.','investigations/interior/areas.pdf · investigations/interior/curvature.pdf'],
      ['From local coefficients to every wavelength','An independent calculation checks 128 signed edge intervals under the stated derivative bounds. Only 73 feed the reconstruction of all 2,400 triangles. The existence of the exact equilibrium and several geometric hypotheses remain external.','investigations/robin/robin.pdf · investigations/rebuild/replay.py'],
      ['Why a ball cannot supply all the walls','A ball has the least area for one unit of volume. Its overlap with a translated copy predicts the fraction of two-point samples that would see the same cell. No random partition can match those predictions on a particular set of 3,079 points in one plane.','investigations/correlations/obstruction.md'],
      ['A stability theorem for two restricted models','The flat power diagram and a quadratic curved-film model each resist small volume-preserving disturbances at every wavelength. A term added to one side of a wall is removed from the other side. This lets a finite calculation control arbitrarily large repeats. The exact soap film has additional motions.','proofs/quadratic.md'],
      ['The smooth foam at a doubled period','Taking Jeong’s local geometric enclosures as inputs, an additional comparison bounds the continuous normal speeds on a 64-cell torus. The second variation is positive after removing translations and imposing all chamber volumes. This statement concerns small motions of the films.','proofs/double.md'],
      ['Waves of 200 blocks and longer','The smooth long-wave inequality is conditional on the stated equilibrium data. It covers every direction up to a reduced frequency of 0.01. On the axis this includes wavelengths of 200 blocks or longer. The full argument below includes intermediate wavelengths. The animation uses computed eigenvectors from the separate quadratic model.','proofs/acoustic.md'],
      ['Every frequency of the smooth network','The conditional calculation combines the outer grid with 79,439 tests of 16 by 16 matrices on the inner rays. Interpolation bounds cover the points between samples, including waves that never exactly repeat. Translation is the only zero mode.','proofs/directions.md'],
      ['Small changes and new neighbors','The local argument extends to marked deformations whose displacement changes slowly across a cell. A separate selection argument studies arbitrary changes of topology when the volume of disagreement stays small in every unit ball. Both depend on the stated geometry and regularity inputs.','proofs/strain_uniform.md · proofs/selection.md'],
      ['An affine change and nonperiodic drift','Under the same smooth and regularity assumptions, the comparison also allows a small shear of the lattice and a displacement that can grow without bound. Its variation across each cell must stay small. Uniform local agreement of the labelled volumes is essential.','proofs/affine.md'],
      ['Every sequence in the Layers experiment','An exact comparison on 128 windows of seven bits covers arbitrarily long repeats and nonrepeating stacks. When their junctions stay within 0.006 and stretch by at most 20% relative to the specified uncorrected power diagrams, even freely curved walls cannot lower the mean area below 5.2889.','proofs/laminate.md'],
      ['A pattern that cannot fill space','A candidate with seven barrels per dodecahedron passes the first local matching tests. Two walks through its junctions fail to commute at every repeat length. The configuration cannot appear on a three-torus or in the specified bounded-diameter Euclidean tilings.','proofs/assembly.md'],
      ['Can barrels fill a periodic block?','In the two-link model, building only with 14-face barrels gives too many cells within a fixed number of steps. In the simply connected lift, at least r to the fourth power cells lie within 6r steps. A three-dimensional periodic foam grows at most cubically.','investigations/adjacency/barrels.pdf'],
      ['Why compare two distances?','A longer chord can cross several walls and end in its original cell. Comparing disagreement at two scales bounds the error from three-cell junctions. This gives a finite calculation for any positive tolerance. A coarse version selects cubes even though cubes have too much area.','investigations/sampling/sampling.pdf'],
      ['How many choices must the search remember?','A grid with n to the fifteenth power sites allows a shorter description in terms of boundaries. Thin slabs divide it into regions whose interiors can be optimized separately once the boundary pattern and volume counts are fixed. The cost is still exponential.','investigations/sparse/sparse.pdf'],
      ['Finite tests at a chosen accuracy','A finite box may contain incomplete cells. Allowing volumes up to one gives a lower bound. Completing the pieces with material from a sparse supply of distant boxes gives an upper bound. The proof gives a convergent finite procedure, with very large computational cost.','proofs/finite.md']
    ].map(([a,b,c],i)=>'<details '+(i===0?'open':'')+'><summary>'+a+'</summary><p>'+b+'</p><code>'+c+'</code></details>').join('')+'<p class="note">These are research claims with computational review. The all-period comparison is conditional on the specified smooth geometry. The global optimum remains open.</p>';
  bindClock();bindFrequency();
}
function ruler(h){
  const t=h?['5.28833000000','5.28833899309']:['5.180253','5.28833899309'];
  return '<svg viewBox="0 0 620 128" role="img" aria-label="'+(h?'Target to construction':'Unresolved interval')+'"><path d="M16 62H604" stroke="#bed5d4" stroke-width="6"/>'+Array.from({length:41},(_,i)=>'<path d="M'+(16+14.7*i)+' 71v'+(i%5?5:10)+'" stroke="#92b3b4"/>').join('')+'<path d="M16 45V74M604 45v29" stroke="#156979" stroke-width="2"/><text x="16" y="35" font-size="23" fill="#173b3d">'+t[0]+'</text><text x="604" y="35" text-anchor="end" font-size="23" fill="#173b3d">'+t[1]+'</text><g font-size="16" fill="#405654"><text x="16" y="108">'+(h?'Target':'Lower bound')+'</text><text x="604" y="108" text-anchor="end">Construction</text></g></svg>'
}
function tabs(){
  const s=cfg,mode=s.tab==='motion',comp=s.tab==='stacks',pr=s.tab==='proof';
  $('#frame').dataset.mode=s.tab;
  $('#frame').dataset.strips=String(isStrip());
  $('#frame').dataset.wheels=String(isWheels());
  all('nav button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.tab===s.tab));
  $('#work').hidden=pr;$('#proof').hidden=!pr;$('#view').hidden=pr;$('#save').hidden=pr;
  $('#wheelView').hidden=!isWheels();$('#scene').hidden=isWheels()||pr;
  if(isWheels()){
    $('#view').hidden=true;stackSettings();showWheels(0);return;
  }
  if(pr){evidence();return}
  if(s.tab==='layers'){
    $('#settings').innerHTML=group('Eight layers',switchBits(s.bits)+'<p>Flip a digit. A 1 removes one site and shifts its neighbors. Each cell keeps exactly one unit of volume.</p>')+
       group('Patterns','<div class="patterns">'+[['00000000','No defects'],['00010000','One defect'],['00011000','Adjacent pair'],['01010101','Alternating'],['11111111','Every layer']].map(([b,t])=>'<button data-bits="'+b+'" aria-pressed="'+(b===s.bits)+'" class="'+(b===s.bits?'current':'')+'">'+t+'</button>').join('')+'</div>');
  }else if(mode){
    $('#settings').innerHTML=group('Wavelength','<div class="waveswitch">'+waves.map((w,i)=>'<button aria-pressed="'+(i==s.w)+'" data-tune="'+i+'" class="'+(i===s.w?'current':'')+'">'+w.period+'</button>').join('')+'</div><p>Blocks in one cycle</p>')+
      group('Motion','<button class="primary" id="play"></button><div class="rangeHead"><label for="phase">Phase</label><output id="phaseVal"></output></div><input id="phase" type="range" min="0" max="360"><div class="rangeHead"><label for="amp">Amplitude</label><output id="ampVal"></output></div><input id="amp" type="range" min="0" max="24">');
    if(waves[s.w].period>12){
      $('#settings').innerHTML+=group('Window','<div class="rangeHead"><label for="start">First block</label><output id="startVal"></output></div><input type="range" id="start" min="0" max="'+(waves[s.w].period-4)+'">');
      $('#start').value=s.start;$('#startVal').value=s.start+1;
      $('#start').oninput=e=>{s.start=+e.target.value;$('#startVal').value=s.start+1;paint()};
    }
    $('#amp').value=s.amplitude*100;$('#ampVal').value=s.amplitude.toFixed(2);
    $('#amp').oninput=e=>{s.amplitude=+e.target.value/100;$('#ampVal').value=s.amplitude.toFixed(2);paint()};
    $('#phase').oninput=e=>{s.playing=false;s.phase=+e.target.value/360;playlabel();paint()};
    $('#play').onclick=()=>{s.playing=!s.playing;playlabel();if(s.playing){last=performance.now();request()}};
    playlabel();phaseLabel();
  }else if(comp){
    stackSettings();
  }else{
    $('#settings').innerHTML=group('Arrangement',choices('view',[['eight','One repeat'],['shell','Neighbors'],['one','12-face cell'],['long','14-face cell']]))+group('Interfaces',splitButtons('Flat','Curved','curved',s.curved));
  }
  const layers=s.tab==='layers',data=layers?layerModel(s.bits):payload[comp?s.stack:'S'];
  if(isStrip())stripIntro(data);
  else{
    const word=layers?'Build a layered foam':mode?'A wave through '+(8*waves[s.w].period).toLocaleString('en-US')+' cells':comp?labels[s.stack]:s.view==='one'?'The 12-face cell':s.view==='long'?'The 14-face cell':s.view==='shell'?'A cell and its neighbors':'Weaire–Phelan foam';
    $('#name').textContent=word;
    $('#lede').textContent=layers?'A repeating strip of '+data.sites.length+' equal-volume cells. The ends join after a possible sideways shift.':mode?(waves[s.w].period>12?'Four blocks of a long wave. The full cycle appears below.':'A computed motion enlarged for visibility. Volumes are fixed to first order.'):comp?'Compare numerical areas from the same curved-film model.':s.curved?'A unit-volume partition built from curved films.':'The equal-volume power diagram has planar walls.';
    $('#mLabel').textContent=layers?'Mean area, rounded':mode?'Quadratic model cost':comp?'Estimated mean area':s.curved?'Mean area upper bound':'Mean area, rounded';
    $('#mValue').textContent=layers?((data.top+data.bottom)/2).toFixed(8):mode?(waves[s.w].period>12?waves[s.w].value.toPrecision(6):waves[s.w].value.toFixed(6)):comp?estimate(s.stack).toFixed(8):s.curved?'5.28833899308713':'5.29695041726';
  }
  syncView();scene.resize();scene.build(data,s);showData();paint(true)
}
function playlabel(){
  const e=$('#play');if(e)e.innerHTML=cfg.playing?logo('pause')+'Pause wave':logo('play')+'Play wave'
}
function phaseLabel(){if($('#phase')){$('#phase').value=Math.round(cfg.phase*360);$('#phaseVal').value=Math.round(cfg.phase*360)+'°'}}
function syncView(){
  for(let id of ['spread','cut']){$('#'+id).value=Math.round(100*cfg[id]);$('#'+id+'Val').value=$('#'+id).value+'%'}
  $('#wire').checked=cfg.wire;
  const single=cfg.tab==='geometry'&&['one','long'].includes(cfg.view);
  for (let e of [$('#spread'),$('#spread').previousElementSibling])e.hidden=single
}
function resetView(){
  Object.assign(cfg,{spread:.16,zoom:1,az:-.63,el:.42,wire:false,selected:-1,cut:0,blueOnly:false});
  if(cfg.tab==='motion')Object.assign(cfg,{az:-.10,el:1.05,spread:.015,start:0,phase:.16,amplitude:.14,playing:false});
  if(cfg.tab==='layers')Object.assign(cfg,{az:-.19,el:.58,spread:.095});
  if(cfg.tab==='stacks')Object.assign(cfg,{az:-.55,el:.46,spread:.10});
  if(isStrip())Object.assign(cfg,{az:.53,el:.52,spread:.13});
  if(cfg.tab==='geometry'&&cfg.view==='shell')Object.assign(cfg,{cut:.42,spread:.20});
}
function tune(i){cfg.w=i;cfg.start=0;cfg.selected=-1;tabs()}
function compass(){
  let svg='<svg viewBox="0 0 76 76">';
  for(let k of [0,1,2]){
    let x=scene.R[0][k],y=-scene.R[1][k],h=['#b86c19','#226776','#435965'][k];
    svg+='<path d="M38 38l'+x*22+' '+y*22+'" stroke="'+h+'" stroke-width="1.6"/><text x="'+(38+x*30)+'" y="'+(42+y*30)+'" fill="'+h+'" text-anchor="middle" font-size="12">'+'xyz'[k]+'</text>';
  }
  $('#compass').innerHTML=svg+'<circle cx="38" cy="38" r="2.5" fill="#284340"/></svg>';
}
let raf=0,last=0;
function request(){if(!raf)raf=requestAnimationFrame(tick)}
function tick(t){
  raf=0;
  if(cfg.tab==='motion'&&cfg.playing){
    cfg.phase=(cfg.phase+Math.min(50,t-last)/4500)%1;last=t;
    phaseLabel();scene.draw(cfg);overview();request();
  }
}
function paint(setup=false){
  if(cfg.tab==='proof'||isWheels())return;
  if(setup){scene.setup(cfg);compass()}scene.draw(cfg);overview()
}
function zoom(r){cfg.zoom=Math.max(.48,Math.min(3.5,cfg.zoom*r));paint(true)}
function reset(){resetView();tabs()}
for(let b of all('nav button'))b.onclick=()=>{if(cfg.tab===b.dataset.tab)return;cfg.tab=b.dataset.tab;resetView();tabs();if(innerWidth<681)scrollTo(0,0)};
$('#side').addEventListener('click',e=>{
  let b=e.target.closest('button');if(!b)return;
  if(b.hasAttribute('data-tune'))return tune(+b.dataset.tune);
  if(b.dataset.toggle!==undefined||b.dataset.bits!==undefined){
    const i=Number(b.dataset.toggle);
    cfg.bits=b.dataset.bits||[...cfg.bits].map((k,j)=>i===j?String(1-Number(k)):k).join('');
    cfg.selected=-1;tabs();
    if(Number.isInteger(i))document.querySelector('[data-toggle="'+i+'"]').focus({preventScroll:true});
    return;
  }
  for(let key of ['view','stack','curved','near'])if(key in b.dataset){
    const compare=key==='stack'&&isStrip()&&b.dataset.stack in strips;
    cfg[key]=['curved','near'].includes(key)?!!Number(b.dataset[key]):b.dataset[key];cfg.selected=-1;
    if(key==='view'||(key==='stack'&&!compare))resetView();
    tabs();
    if(key==='stack'&&isStrip())$('#stack-'+cfg.stack).focus({preventScroll:true});
    break;
  }
});
$('#proof').onclick=e=>{if(e.target.dataset.near!==undefined){cfg.near=!!Number(e.target.dataset.near);tabs()}};
for(let id of ['spread','cut'])$('#'+id).oninput=e=>{cfg[id]=+e.target.value/100;syncView();paint(true)};
$('#wire').onchange=e=>{cfg.wire=e.target.checked;paint()};
$('#in').onclick=()=>zoom(1.16);$('#out').onclick=()=>zoom(1/1.16);$('#reset').onclick=reset;
$('#help').onclick=()=>{$('#guide').showModal();cfg.playing=false;playlabel()};
$('#close').onclick=()=>$('#guide').close();
$('#save').onclick=()=>{
  if(isWheels())return saveWheels();
  let c=document.createElement('canvas');c.width=scene.W;c.height=scene.H;
  const ctx=c.getContext('2d');ctx.fillStyle='white';ctx.fillRect(0,0,c.width,c.height);ctx.drawImage(scene.canvas,0,0);
  let a=document.createElement('a');a.href=c.toDataURL();a.download='kelvin-'+cfg.tab+'.png';a.click()
};
let drag=null;const canvas=scene.canvas;
canvas.onpointerdown=e=>{canvas.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,cfg.az,cfg.el]};
canvas.onpointermove=e=>{
  if(!drag)return;
  let [x,y,a,b]=drag;
  cfg.az=a-(e.clientX-x)*.008;cfg.el=Math.max(-1.54,Math.min(1.54,b+(e.clientY-y)*.008));paint(true)
};
canvas.onpointerup=e=>{
  if(drag&&Math.hypot(drag[0]-e.clientX,drag[1]-e.clientY)<4){
    const box=canvas.getBoundingClientRect();const i=scene.pick(cfg,e.clientX-box.left,e.clientY-box.top);
    cfg.selected=cfg.selected===i?-1:i;showData();paint()
  }
  drag=null
};
canvas.onpointercancel=()=>drag=null;
canvas.addEventListener('wheel',e=>{if(e.ctrlKey||e.metaKey)return;e.preventDefault();zoom(Math.exp(-Math.sign(e.deltaY)*Math.min(.15,Math.abs(e.deltaY)*.002)))},{passive:false});
canvas.onkeydown=e=>{
  if(e.key==='Escape'){cfg.selected=-1;showData()}
  else if(e.key.toLowerCase()==='r')reset();
  else if(e.key==='+'||e.key==='=')zoom(1.08);
  else if(e.key==='-')zoom(1/1.08);
  else if(e.key.startsWith('Arrow')){
    cfg.az+=({ArrowRight:.13,ArrowLeft:-.13}[e.key]||0);
    cfg.el=Math.min(1.54,Math.max(-1.54,cfg.el+({ArrowDown:.13,ArrowUp:-.13}[e.key]||0)))
  }else return;
  e.preventDefault();paint(true);
};
document.addEventListener('visibilitychange',()=>{if(document.hidden){cfg.playing=false;playlabel()}});
tabs();new ResizeObserver(()=>{if(cfg.tab!=='proof'&&!isWheels()){scene.resize();paint(true)}}).observe($('#scene'));
