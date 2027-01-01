// Local DOM integration checks. Pass the path to LinkeDOM's standalone worker
// or install linkedom as a development dependency. No browser or network needed.
import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {join} from 'node:path';
import assert from 'node:assert/strict';
import vm from 'node:vm';
const {parseHTML,HTMLElement} = await import(process.argv[2]?pathToFileURL(process.argv[2]).href:'linkedom');
const dir=fileURLToPath(new URL('../atlas/', import.meta.url));
const html=readFileSync(join(dir,'index.html'),'utf8');
const js=readFileSync(join(dir,'records.js'),'utf8')+'\n'+readFileSync(join(dir,'app.js'),'utf8');
const standalone=readFileSync(join(dir,'../dist/Quantum-Ruler.html'),'utf8');
const sourceFromFile=[...standalone.matchAll(/<script>\n([\s\S]*?)<\/script>/g)].map(m=>m[1]).join('\n');
assert.equal(sourceFromFile,js);
const failures=[];
const results=[];
for (const width of [1440,768,390]){
  const {document}=parseHTML(html);
  const loc={hash:'#dimpy'};
  const window={scrollTo(){},addEventListener(name,f){this[name]=f}};
  const obs={log(){},error(e){failures.push(e)}};
  const ctx=vm.createContext({document,window,location:loc,console:obs,requestAnimationFrame:f=>f()});
  HTMLElement.prototype.getBoundingClientRect=function(){return {width:width>1000?736:width>700?340:322}};
  const el=id=>document.getElementById(id);
  const signal=(id,event,props)=>el(id)['on'+event]({target:props});
  const select=(id,i)=>{
    const elm=el(id);
    elm.selectedIndex=i;
    Array.from(elm.options).forEach((b,k)=>b.selected=k===i);
    if(elm.value!==String(i))Object.defineProperty(elm,'value',{configurable:true,value:String(i)});
    elm.onchange({target:elm});
  };
  const run=text=>vm.runInContext(text,ctx);
  run(js);
  const read=()=>run('exported');
  const go=route=>{
    loc.hash='#'+route; window.hashchange();window.resize();
    assert.equal(document.querySelectorAll('h1').length,1);
    assert.ok(el('main').textContent.length>100);
    assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
    for(const svg of el('main').querySelectorAll('svg')){
      assert.doesNotMatch(svg.outerHTML,/NaN|undefined|Infinity/);
      assert.equal(svg.getAttribute('role'),'img');
      if(process.argv[3])writeFileSync(join(process.argv[3],route+'-'+svg.parentNode.id+'-'+width+'.svg'),svg.outerHTML);
    }
    if(failures.length)throw failures[0];
    results.push(document.title);
  };
  go('dimpy');
  assert.equal(read().depth_lower,386);
  assert.equal(read().rectangle_columns,193);
  assert.match(el('ladder').innerHTML,/193 of 210/);
  for(const l of el('ladder').querySelectorAll('line')){
    assert.ok(+l.getAttribute('x2')<=+el('ladder').querySelector('svg').getAttribute('viewBox').split(' ')[2]);
  }
  signal('model','change',{value:'2'});
  assert.equal(read().rectangle_columns,24);
  signal('temps','click',{dataset:{temp:'1500'}});
  assert.equal(read().rectangle_columns,1);
  signal('temp','input',{value:''+run('record.ladder[0].rows.length-1')});
  assert.equal(read().rectangle_columns,0);
  assert.match(el('reading').textContent,/do not exclude/);
  for(const material of ['kybse2','kcuf3']){
    go(material);
    assert.equal(read().depth_lower,material==='kybse2'?6:5);
    for(let temper=0;temper<(material==='kybse2'?3:1);temper++){
      signal('peakTemp','change',{value:String(temper)});
      for(let cost=0;cost<7;cost++){
        signal('peakCost','change',{value:String(cost)});
        for(let i=0;i<(material==='kybse2'?5:3);i++){
          signal('peakAxes','change',{value:String(i)});
          const e=run('ref.'+material+'.rows['+(7*temper+cost)+'].bounds['+i+']');
          assert.equal(read().depth_lower,e.depth_lower);
          assert.equal(read().response,e.response);
          assert.equal(read().density_lower,e.density_lower);
          assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
        }
      }
    }
  }
  go('bpcb');
  assert.equal(read().mean_concurrence_lower,'0.5007723');
  assert.equal(read().four_spin_test,'excluded');
  assert.equal(read().alternative_fit.field_T,read().field_T);
  signal('runs','click',{closest(){return {dataset:{run:'6'}}}});
  assert.equal(read().temperature_K,'5/2');
  go('copper');
  assert.equal(read().singlet_on_cut_lower,'3/4');
  for(let budget=0;budget<7;budget++){
    signal('err','change',{value:budget});
    for(let i=10;i<=20;i++){
      signal('cut','input',{value:i});
      const rate=read();
      assert.equal(rate.cut_fraction,run('record.cut_scan['+budget+']['+(i-10)+'].cut_fraction'));
      assert.match(el('cuRead').textContent,/Bell pairs/);
    }
  }
  go('cftd');
  assert.equal(read().decision,'excluded');
  signal('planeChoice','change',{value:'5'});
  assert.equal(read().decision,'unresolved');
  go('diamond');
  assert.equal(read().geometry.thickness_nm_lower,'0.06097929');
  assert.equal(read().geometry.diameter_nm_lower,'1.56115811');
  assert.equal(read().seven_spin_preparation.genuine_weight_lower,'0.13800000');
  assert.equal(read().assisted_pair_prediction.pair_concurrence_gain_lower,'0.302522474');
  assert.equal(read().distinct_output_templates_lower,9);
  for(let idx=0;idx<11;idx++){
    signal('placement','change',{value:''+idx});
    const current=read();
    assert.equal(current.geometry.sites.length,[4,7,8,9].includes(idx)?4:5);
    assert.equal(current.joint_nonplanar_factor,![0,4,10].includes(idx));
    const plotted=run('carbonBasis(exported.geometry.sites).thickness*.0891');
    assert.ok(Math.abs(plotted-Number(current.geometry.thickness_nm_lower))<1e-8);
    for(let tilt of [0,23,47,80,90]){
      signal('tilt','input',{value:''+tilt});
      assert.doesNotMatch(el('slab').innerHTML,/NaN|undefined|Infinity/);
      assert.equal(read().geometry.thickness_nm_lower,current.geometry.thickness_nm_lower);
      assert.equal(el('slab').querySelectorAll('circle').length,current.geometry.sites.length*3);
    }
    for(let b=0;b<5;b++){
      signal('overlap','change',{value:''+b});
      assert.equal(read().seven_spin_preparation.ghz_floor,run('ref.diamond.scenarios['+b+'].groups[4].ghz_floor'));
      assert.equal(read().distinct_output_templates_lower,b<3?9:8);
    }
  }
  go('sr2cuo3');
  assert.equal(read().depth_lower,11);
  for(let strict of [true,false]){
    el('strict').checked=strict;el('strict').onchange();
    for(let temperature=0;temperature<2;temperature++){
      signal('orbitalTemp','change',{value:''+temperature});
      for(let j=0;j<7;j++){
        signal('retention','change',{value:''+j});
        for(let k=0;k<3;k++){
          signal('response','change',{value:''+k});
          const index=7*temperature+j;
          const eq=(strict?'ref.sr2cuo3.rows['+index+'].bounds':'record.orbital_inclusive['+index+']')+'['+k+']';
          assert.equal(read().depth_lower,run(eq+'.depth_lower'));
          assert.equal(read().ratio_strict,strict);
          if(!j&&k===2)assert.equal(read().depth_lower,(temperature?9:15)-(strict?0:1));
          assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity|null/);
        }
      }
    }
  }
  go('limits');
  for(let i=0;i<17;i++){
    signal('wave','input',{value:''+i});
    assert.equal(read().selected_index,i);
    assert.equal(el('waveValue').value,read().band.dispersion[i].q_over_pi);
    assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
  }
  go('probe');
  assert.equal(read().displayed_status,'excluded');
  assert.match(el('weightResult').textContent,/0.8302/);
  signal('strategy','click',{dataset:{s:'0'}});
  assert.equal(read().displayed_status,'unresolved');
  assert.equal(read().displayed_score_lower,'32713/16500');
  signal('strategy','click',{dataset:{s:'1'}});
  assert.equal(read().displayed_status,'excluded');
  go('scans');
  assert.equal(read().excluded,true);
  assert.equal(read().sufficient_ratio_exceed,'2.14821');
  assert.equal(run('thermalFloor(250000000n,1500000000n)'),5586048917n);
  const edit=(id,value)=>{el(id).value=value;el(id).oninput()};
  edit('cap','');
  assert.equal(read(),null);
  assert.equal(el('save').disabled,true);
  edit('cap','200');
  assert.equal(read().excluded,false);
  edit('cap','20');
  edit('eFloor','0');
  assert.equal(read().excluded,false);
  edit('eFloor','0.25');
  edit('tUpper','-1');
  assert.equal(read(),null);
  el('example').onclick();
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-leg.json'),JSON.stringify(read().input));
  select('scanMode',1);
  assert.equal(read().excluded,true);
  assert.match(read().result,/multiple of 6/);
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-comb.json'),JSON.stringify(read().input));
  edit('period','3.1');
  assert.equal(read(),null);
  el('clear').onclick();
  assert.equal(read(),null);
  go('fisher');
  assert.equal(read().depth_lower,6);
  el('patch').checked=true;el('patch').onchange();
  assert.equal(read().planar_diameter_squared_or_interlayer_lower,9);
  edit('signal','2.000000001');assert.equal(read().depth_lower,4);
  edit('signal','2');assert.equal(read().depth_lower,2);
  edit('signal','2.82');assert.equal(read().planar_diameter_squared_or_interlayer_lower,7);
  edit('signal','2.51');assert.equal(read().planar_diameter_squared_or_interlayer_lower,0);
  edit('signal','3.58');assert.equal(read().depth_lower,8);
  select('axisCount',1);assert.equal(read().depth_lower,6);
  select('axisCount',0);assert.equal(read().depth_lower,4);
  edit('signal','3');assert.equal(read().depth_lower,3);
  edit('signal','-0.5');assert.equal(read(),null);
  go('plaquette');
  assert.equal(read().excluded,true);
  assert.equal(read().observable_upper,'-4855760000000/1000000000000');
  edit('legUpper','0');
  assert.equal(read().excluded,false);
  edit('magLower','0.8');
  assert.equal(read(),null);
  el('clear').onclick();
  assert.equal(read(),null);
  go('test');
  assert.equal(read().excluded,true);
  assert.equal(read().upper,'-0.50');
  const mode=el('testMode');
  for(const [i,limit] of [[0,'-0.25'],[1,'-0.46045'],[2,'-0.58408']]){
    mode.selectedIndex=i;
    [...mode.options].forEach((el,k)=>el.selected=k===i);
    if(mode.value!==String(i))Object.defineProperty(mode,'value',{configurable:true,value:String(i)});
    mode.onchange();
    assert.equal(read().excluded,true);
    el('upper').value=limit;
    el('upper').oninput();
    assert.equal(read().excluded,false);
    el('upper').value=limit+'0001';
    el('upper').oninput();
    assert.equal(read().excluded,true);
    el('upper').value='-4';
    el('upper').oninput();
    assert.equal(el('save').disabled,true);
    el('clear').onclick();
    assert.equal(read(),null);
  }
  go('swaps');
  assert.equal(read().boltzmann_ratio,'7/6');
  assert.equal(read().E,'entangled');
  assert.equal(read().O,'separable');
  for(let i=0;i<=90;i++){
    signal('chill','input',{value:''+i});
    const a=(1+i/300)**8;
    assert.equal(read().E,a>3?'entangled':'separable');
    assert.equal(read().O,a>5?'entangled':'separable');
    assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
  }
  signal('swapChoices','click',{dataset:{i:'30'}});
  assert.equal(read().E,'separable');
  go('repeat');
  assert.equal(read().status,'excluded');
  el('planar').onclick();
  assert.equal(read().status,'admitted');
  el('clear').onclick();
  assert.equal(read(),null);
  edit('fmin','0.82437673');
  assert.equal(read().status,'admitted');
  edit('fmin','0.82437674');
  assert.equal(read().status,'excluded');
  edit('fmin','1.79');
  assert.equal(read().status,'excluded');
  edit('fmax','1.78');assert.equal(read(),null);
  edit('fmax','');edit('fmin','50');
  assert.equal(read().status,'feasibility unverified');
  edit('fmin','-1');assert.equal(read(),null);
  el('published').onclick();
  assert.equal(read().status,'excluded');
  assert.equal(read().witness,'network.all_readings.width');

  go('sweep');
  assert.equal(read().published_work,'unavailable');
  assert.equal(read().thresholds.targets['1'].must_exceed,'0.616626246');
  for(let i=0;i<5;i++){
    select('sweepT',i);
    for(let j=0;j<3;j++){
      select('sweepModel',j);
      for(let axis=0;axis<2;axis++){
        select('sweepG',axis);
        const r=read();
        assert.equal(r.axis_calibration,['esr_g','alternate_magnetization_g'][axis]);
        assert.equal(r.thresholds.targets['1'].must_exceed,run('ref.magnetometry.design['+(5*j+i)+'].targets["1"].must_exceed'));
        assert.doesNotMatch(el('workTable').textContent,/undefined|NaN/);
      }
    }
  }
  for(let k=0;k<12;k++){
    signal('sweepField','input',{value:''+k});
    assert.equal(read().independent_example.results[0].rectangle_columns,[10,9,1][k]||0);
  }
  go('echo');
  assert.equal(read().photons,174549);
  assert.equal(read().available_intervals,2699997);
  const curve=el('photons').querySelector('polyline').getAttribute('points');
  signal('echoCases','click',{dataset:{echo:'1'}});
  assert.match(read().selected_candidate,/maximally entangled/);
  assert.equal(el('photons').querySelector('polyline').getAttribute('points'),curve);
  assert.equal(read().status,'unresolved');
  go('bridges');
  assert.equal(read().model.low_temperature.four_spin_weight_lower,'0.036131616');
  for(let j=0;j<3;j++){
    select('bridgeFit',j);
    for(let i=0;i<12;i++){
      signal('bridgeT','input',{value:''+i});
      assert.equal(read().model.temperature_K,run('ref.bridges.models[Object.keys(ref.bridges.models)['+j+']]['+i+'].temperature_K'));
      if(i===3)assert.match(el('bridgeStatus').textContent,/Genuine/);
      if(i>=10)assert.match(el('bridgeStatus').textContent,/Separable/);
    }
    for(let k=0;k<3;k++){
      select('bridgeAllowance',k);
      const closed=j===0?k===0:j===1?k<2:false;
      assert.equal(read().audit.isothermal_interpretation.status,closed?'incompatible':'open');
    }
  }
  go('quartet');
  assert.equal(read().weight,'0.1650256410');
  edit('weakMin','0.017');
  assert.equal(read().branch,'Critical cut');
  edit('weakMin','0.015');
  assert.equal(read().test,'unresolved');
  edit('weakMin','0.1');
  assert.equal(read().weight,'0.9096410256');
  edit('weakMin','0.11');
  assert.equal(read(),null);
  el('quartetZero').onclick();
  assert.equal(read().test,'unresolved');
  edit('tripMax','0.100');edit('weakMin','0.122909539');
  assert.equal(read().test,'excluded');
  edit('weakMin','0.122909538');
  assert.equal(read().test,'unresolved');
  edit('weakMin','0.3');
  assert.equal(read().weight,'0.9333333333');
  el('clear').onclick();assert.equal(read(),null);
  go('tags');
  assert.equal(read().weight_lower,'0.0700000000');
  assert.equal(read().independent_design.repeats.join(), '1,3,4');
  assert.equal(read().independent_design.axis,'-X');
  edit('tagDraw','008');assert.equal(read().independent_design,null);
  edit('tagDraw','345');assert.equal(read().independent_design.axis,'Y');
  el('tagOne').onclick();assert.equal(read().shared_factor_required,false);
  edit('tagS','.000000001');assert.equal(read().shared_factor_required,true);
  edit('tagLoss','1.1');assert.equal(read(),null);
  el('tagDemo').onclick();assert.equal(read().weight_lower,'0.0700000000');
  el('clear').onclick();assert.equal(read(),null);
  go('nuclei');
  assert.match(el('main').textContent,/uses nitrogen with imaging carbons 6 and 9\./);
  assert.equal(run('ref.isotope.contact_pairs.filter(x=>x.flat_admitted===false).length'),1);
  assert.equal(run('ref.isotope.contact_pairs.find(x=>x.flat_admitted===false).distinct'),789);
  assert.equal(read().width_nm_lower,'0.35445582');
  for(let i=0;i<4;i++){
    select('nModel',i);
    for(let j=0;j<3;j++){
      select('nPrep',j);
      const c=read(),entry=run('Object.values(ref.isotope.profiles)['+i+'].registers['+j+']');
      assert.equal(c.width_nm_lower,entry.width.lower_nm);
      assert.equal(c.sites.length,j+4);
      assert.equal(c.sites[3].index,28);
      for(const v of [0,41,90]){
        signal('nTilt','input',{value:String(v)});
        assert.doesNotMatch(el('nPlanes').innerHTML,/NaN|undefined|Infinity/);
      }
    }
  }
  select('nModel',1);select('nPrep',0);
  signal('nDrift','input',{value:'1'});assert.equal(read().width_nm_lower,'0.00000000');
  select('nPrep',2);assert.equal(read().width_nm_lower,'0.35245582');
  go('nitrogen');
  assert.equal(read().witness_indices.join(),'44,45,46,47');
  assert.equal(read().widths_nm_lower.join(),'0.02203716,0.42605185,0.57764263');
  el('nFine').onclick();assert.equal(read().witness_indices.join(),'46');
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-nitrogen.json'),JSON.stringify(read().input));
  el('nReject').onclick();assert.equal(read().status,'inconsistent');
  edit('n9lo','3.616855073');edit('n9hi','3.616855073');assert.equal(read().witness_indices.length,0);
  edit('n9hi','3.616855074');assert.equal(read().witness_indices.length,176);
  edit('n18hi','0');edit('n18lo','-1');assert.equal(read(),null);
  el('clear').onclick();assert.equal(read(),null);
  go('gradient');
  assert.equal(read().exposure.guaranteed_gain,'0.00651037112');
  assert.equal(read().plan_at_029_rad.shots_each,235299);
  for(let i=0;i<3;i++){
    select('signError',i);select('signPattern',i);
    for(let j=0;j<75;j++){
      signal('signPhase','input',{value:String(j+1)});
      const e=run('ref.gradient.grid['+i+'].rows['+j+']');
      assert.equal(read().exposure.success_floor,e.success_floor);
      assert.equal(read().exposure.product_cap,e.product_cap);
      assert.doesNotMatch(el('signTrace').innerHTML,/NaN|undefined|Infinity/);
    }
  }
  el('signReset').onclick();assert.equal(read().exposure.advantage,false);
  go('blind');
  assert.equal(read().mean_lower,'0.771303464893');
  assert.equal(read().joined_weight_lower,'0.2200237331');
  assert.equal(read().wins_to_exclude_biseparable,616158);
  assert.equal(read().wins_inconsistent_from,626351);
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-blind.json'),JSON.stringify(read().input));
  edit('blindWins','616157');assert.equal(read().status,'beats product');
  edit('blindWins','616158');assert.equal(read().status,'four joined');
  edit('blindWins','626350');assert.equal(read().status,'four joined');
  edit('blindWins','626351');assert.equal(read().status,'inconsistent');
  assert.equal(read().joined_weight_lower,null);
  el('blindOpen').onclick();assert.equal(read().status,'unresolved');
  el('blindFail').onclick();assert.equal(read().status,'inconsistent');
  edit('blindLeak','1.1');assert.equal(read(),null);
  el('blindGood').onclick();edit('blindCount','1.5');assert.equal(read(),null);
  el('clear').onclick();assert.equal(read(),null);
  go('germanium');
  assert.equal(read().pairs.status,'sides stronger');
  assert.equal(read().profiles[0].weight_lower,'0.600000000000');
  assert.match(el('geRead').textContent,/Each diagonal ≤0\.1631/);
  assert.match(el('geRanks').textContent,/47\.63%/);
  assert.match(el('geDecision').textContent,/Every side/);
  for(let i=0;i<2;i++){
    select('geInit',i);
    for(let j=0;j<=30;j++){
      signal('geErr','input',{value:String(j)});
      const r=read(),a=run('ref.pair_order.inputs["'+(i?'from-y':'from-x')+'"].grid['+j+']');
      assert.equal(r.pairs.diagonal_upper_each,a.diagonal_upper_each);
      assert.equal(r.pairs.status,j<=(i?2:7)?'sides stronger':'unresolved');
      assert.equal(r.comparisons.separate.status,j<(i?14:18)?'decrease':'unresolved');
      assert.equal(r.profiles[0].excluded,j<(i?13:19));
      assert.doesNotMatch(el('geBounds').innerHTML,/NaN|undefined|Infinity/);
      const t=[Math.round((i?720:780)-5*j),660-5*j];
      const test=run('orderVerdict('+t[0]+'000000n,'+t[1]+'000000n,770000000n)');
      assert.equal(test.initial_diagonal_max,a.diagonal_upper_each);
      assert.equal(test.initial_margin_lower,a.advantage_lower);
      assert.equal(test.sides_before,a.status==='sides stronger');
    }
  }
  go('routing');
  assert.equal(read().status,'sides to diagonals');
  assert.match(el('rtTable').textContent,/0\.120/);
  for(let j=0;j<=50;j++){
    signal('rtFloor','input',{value:String(j)});
    assert.equal(read().status,j<26?'unresolved':j<44?'sides to diagonals':'inconsistent');
  }
  el('rtNone').onclick();assert.equal(read().status,'unresolved');
  el('rtBad').onclick();assert.equal(read().after.edges,null);
  el('rtOK').onclick();assert.equal(read().after.edges.diagonal.verdict,'entangled');
  go('order');
  assert.equal(read().status,'strict reversal');
  assert.equal(read().diagonal_change_lower_each,'0.325992649304');
  assert.equal(read().horizontal_change_upper_each,'-0.041096714234');
  assert.match(el('ordTable').textContent,/0\.2141/);
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-order.json'),JSON.stringify(read().input));
  for(let j=0;j<=100;j++){
    edit('ordZ',(j/100).toFixed(2));
    const expected=run('ref.pair_order.post_design['+j+']');
    assert.equal(read().later_side_max,expected.side_upper_each);
    assert.equal(read().later_margin_lower,expected.advantage_lower);
    assert.equal(read().diagonals_after,j>75);
  }
  el('ordTie').onclick();assert.equal(read().status,'unresolved');
  edit('ordZ','.750000001');assert.equal(read().status,'strict reversal');
  el('ordBad').onclick();assert.equal(read().status,'inconsistent');
  assert.equal(el('ordTable').textContent,'');
  edit('ordV','1.01');assert.equal(read(),null);
  el('ordPlan').onclick();edit('ordH','.625');assert.equal(read().status,'unresolved');
  el('clear').onclick();assert.equal(read(),null);
  go('cycle');
  assert.equal(read().status,'excluded');
  assert.equal(read().profiles[0].weight_lower,'0.600000000000');
  assert.equal(read().profiles[2].weight_lower,'0.087689437438');
  assert.match(el('cyTable').textContent,/60\.000%/);
  el('cySkew').onclick();assert.equal(read().profiles[1].equal_weight_lower,'0.000000000000');
  assert.ok(Number(read().profiles[1].weight_lower)>.9263);
  assert.ok(Number(read().profiles[2].weight_lower)>.8581);
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-cycle.json'),JSON.stringify(read().input));
  el('cyRing').onclick();assert.equal(read().profiles[0].weight_lower,'0.761257411327');
  assert.equal(read().input.matchings[1][3].join(), '8,1');
  edit('cyFirst','.5');edit('cySecond','.5');
  for(let j=0;j<7;j++){
    select('cyPairs',j);
    assert.equal(read().input.matchings[1].length,j+2);
    assert.equal(read().status,'unresolved');
    assert.doesNotMatch(el('cyDiagram').innerHTML,/NaN|undefined|Infinity/);
  }
  el('cyGe').onclick();edit('cyFirst','1');edit('cySecond','.25');
  assert.equal(read().status,'unresolved');
  edit('cySecond','.250000001');assert.equal(read().status,'inconsistent');
  el('cyFail').onclick();assert.equal(read().status,'inconsistent');
  el('clear').onclick();assert.equal(read(),null);
  go('shots');
  assert.equal(read().status,'strict reversal');
  assert.deepEqual(JSON.parse(JSON.stringify(read().one_at_a_time.map(v=>v[0]))),[4214,5586,4705]);
  if(process.argv[3])writeFileSync(join(process.argv[3],'atlas-shots.json'),JSON.stringify(read().input));
  const counts=[4400,5772,4825],fields=['shH','shV','shD'];
  for(let i=0;i<3;i++){
    const window=Array.from(read().one_at_a_time[i]);
    for(const v of [window[0]-1,window[0],window[1],window[1]+1]){
      edit(fields[i],String(v));
      assert.equal(read()?.status==='strict reversal',v>=window[0]&&v<=window[1]);
    }
    edit(fields[i],String(counts[i]));
  }
  el('shEdge').onclick();assert.equal(read().status,'unresolved');
  el('shBad').onclick();assert.equal(read().status,'check calibration');
  el('shPlan').onclick();edit('shH','5642');assert.equal(read(),null);
  edit('shH','5640.2');assert.equal(read(),null);
  el('clear').onclick();assert.equal(read(),null);
  go('thermal');
  assert.equal(read().cold.filtered_columns,2542438);
  assert.equal(read().warm.status,'leg separable');
  assert.match(el('thVisibility').textContent,/4\.5283/);
  for(let i=0;i<6;i++){
    select('thChoice',i);
    for(let j=0;j<13;j++){
      signal('thField','input',{value:String(j)});
      assert.equal(read().cold.filtered_columns,run('ref.field_windows.cases['+i+'].rows['+j+'].filtered_columns'));
      assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
    }
  }
  select('thHot',1);assert.equal(read().warm.status,'open');
  select('thHot',2);assert.equal(read().warm.status,'leg separable');
  go('series');
  assert.equal(read().reference_only.rows[0].fraction_entangled_then_separable_lower,'0.3520023099');
  for(let i=0;i<3;i++){
    select('cuProfile',i);
    for(let j=0;j<4;j++){
      select('cuTransfer',j);
      for(let k=0;k<6;k++){
        select('cuRow',k);
        assert.equal(read().selected_row,k);
        assert.equal(read().reference_only.reference_model.status,'separable');
        assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
      }
    }
    select('cuErrors',0);assert.equal(read().separate_model_audit.status,'incompatible');
    select('cuErrors',1);assert.equal(read().separate_model_audit.status,'open');
  }
  go('pair-heat');
  assert.equal(read().selected.status,'entangled');
  for(let j=0;j<3;j++){
    select('soloProfile',j);
    for(let k=0;k<=1;k++){
      select('soloMode',k);
      for(let i=0;i<12;i++){
        select('soloT',i);
        if(k===1&&i===3)assert.equal(read().selected.status,'entangled');
        if(k===1&&i===9)assert.equal(read().selected.status,'separable');
        assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
      }
    }
  }
  go('change');
  assert.equal(read().selected.infimum[0],'0.2420213181');
  const crossInputs=[];
  function collect(){
    if(width===1440&&process.argv[3])crossInputs.push({input:read().input,result:read().selected||read()});
  }
  collect();
  for(let i=0;i<2;i++){
    select('chgSame',i);
    for(let j=0;j<4;j++){
      select('chgD',j);
      for(let k=0;k<17;k++){
        select('chgR',k);
        assert.equal(read().selected.identical_warm_pairs,Boolean(i));
        assert.equal(read().input.relative_rms,read().selected.relative_rms);
        if(k===0||k===5||k===12||k===16)collect();
        assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
      }
    }
  }
  go('both-sides');
  assert.equal(read().selected.each_side_lower,3);
  assert.equal(read().selected.normalized_positive_contrast_lower,'2.7975998782');
  for(let j=0;j<10;j++){
    select('csFamily',j);
    assert.ok(read().separate_illustration.each_side_lower>=3);
  }
  edit('csSum','');assert.equal(read().selected.each_side_lower,1);
  edit('csSum','0');assert.equal(read(),null);
  el('csClear').onclick();assert.equal(read(),null);
  el('csExample').onclick();
  for(let j=0;j<3;j++){
    select('csAxes',j);
    for(const t of ['0.30','1.50','4']){
      edit('csT',t);
      for(const r of ['','500']){
        edit('csSum',r);
        for(const o of ['20','880','990','1125']){
          edit('csOdd',o);
          assert.equal(read().input.axes,j+1);
          assert.ok(!el('save').disabled);
          collect();
        }
      }
    }
  }
  go('line-scan');
  assert.equal(read().selected.depth_lower,4);
  assert.equal(read().selected.possible_exceptions[0],3);
  edit('lsGain','0.8894');assert.equal(read().selected.depth_lower,2);
  signal('lsPresets','click',{dataset:{gain:'0.8898'}});
  assert.equal(read().selected.depth_lower,4);
  edit('lsGain','1.1');assert.ok(read());edit('lsGain','1.11');assert.equal(read(),null);
  edit('lsGain','0.90');select('lsBad',0);assert.equal(read().selected.status,'incompatible');
  select('lsBad',1);select('lsWidth',2);assert.equal(read().selected.status,'incompatible');
  select('lsShift',1);select('lsWidth',0);assert.equal(read().selected.depth_lower,2);
  for(let o=0;o<2;o++)for(let i=0;i<5;i++){
    select('lsShift',o);
    select('lsErrors',i);
    for(let w=0;w<3;w++){
      select('lsWidth',w);
      for(let a=0;a<2;a++){
        select('lsAxes',a);
        for(let b=0;b<2;b++){
          select('lsBad',b);
          for(const g of ['0','0.80','0.8894','0.8898','0.90','1.10']){
            edit('lsGain',g);collect();
            assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
            assert.ok(!el('save').disabled);
          }
        }
      }
    }
  }
  go('pair-map');
  assert.equal(read().selected.category,'far_cross');
  assert.equal(read().selected.status,'separable');
  assert.equal(read().rectangle_columns_lower,193);
  el('mapAlong').onclick();assert.equal(read().selected.concurrence_interval[0],'0.2813722');
  el('mapRung').onclick();assert.equal(read().selected.concurrence_interval[0],'0.0149990');
  el('mapEnds').onclick();assert.equal(read().selected.column_offset,192);
  for(let i=0;i<14;i++){
    select('mapT',i);
    for(let j=0;j<2;j++){
      select('mapLeg',j);
      for(let d of [0,1,2,3,4,7,8,192,999999]){
        edit('mapD',String(d));
        if(!d&&j){assert.equal(read(),null);continue;}
        const q=read().selected;
        assert.equal(q.column_offset,d);
        assert.equal(q.same_leg,Boolean(j));
        if(d>=2||i>=10)assert.equal(q.status,'separable');
        if(d===0&&i===9)assert.equal(q.status,'separable');
        assert.doesNotMatch(el('mapPic').innerHTML,/NaN|undefined|Infinity/);
        collect();
      }
    }
  }
  for(const a of ['','-3','0.5','e1','1000000']){edit('mapD',a);assert.equal(read(),null);}
  el('mapRung').onclick();assert.equal(read().selected.status,'separable');
  go('vanadate');
  assert.equal(read().endpoints.aligned_triple_change,true);
  assert.equal(read().endpoints.pair_loss_fraction_lower,'0.210074472353');
  assert.equal(read().independent_integral_audit.status,'incompatible');
  select('vaAudit',3);assert.equal(read().independent_integral_audit.status,'open');
  for(let t=0;t<5;t++){
    select('vaTemp',t);
    for(let i=0;i<8;i++){
      select('vaCost',i);
      for(let j=0;j<6;j++){
        select('vaDebit',j);
        const expected=run('ref.vanadate.cases['+(t*48+i*6+j)+']');
        assert.equal(read().endpoints,expected);
        assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
      }
    }
  }
  go('levels');
  assert.equal(read().selected.debit_boundary_lower_J_per_mol_K,'0.651929006627');
  assert.equal(read().selected.status,'displacement-averaged projected pair separable');
  select('lvEquiv',1);assert.equal(read().selected.status,'every projected pair separable');
  select('lvMat',1);assert.equal(read().independent_mixing_test,null);
  assert.doesNotMatch(read().input.source,/17\.1/);
  for(let s=0;s<2;s++){
    select('lvEquiv',s);
    for(let j=0;j<10;j++){
      select('lvExcited',j);
      for(let k=0;k<9;k++){
        select('lvDebit',k);
        assert.equal(read().selected.translation_equivalent,Boolean(s));
        if(k===0||k===3||k===8)collect();
        if(k===0&&j===0)assert.equal(read().selected.status,'inconsistent');
        assert.doesNotMatch(el('main').textContent,/NaN|undefined|Infinity/);
      }
    }
  }
  go('entropy');
  assert.equal(read().loss_lower,'0.0264956952');
  collect();
  for(let i=0;i<4;i++){
    select('enSym',i);
    for(let x of ['0','4.567185402','4.567185403','5.165165862','5.165165863','5.2','5.464156091','5.464156092','5.763146321','5.763146322','5.83']){
      edit('enDebit','0');edit('enGross',x);
      collect();
    }
  }
  el('enAbove').onclick();assert.equal(read().status,'inconsistent');
  assert.equal(el('enFacts').textContent,'');
  el('enDemo').onclick();assert.equal(read().status,'all pairs separable');
  edit('enCold','.751');assert.equal(read(),null);
  el('clear').onclick();assert.equal(read(),null);
  go('heat');
  assert.equal(read().status,'incompatible');
  assert.equal(read().entropy_increment_upper_J_per_mol_K,'5.411494519501');
  collect();
  el('htEarly').onclick();assert.equal(read().status,'open');collect();
  el('htDemo').onclick();
  for(let j of ['.000000001','.02','.1','1','2','10','17.999999999','19.99']){
    edit('htLo',j);
    for(let x of ['.00001','.1','.35','1.0','5','70']){
      edit('htPeak',x);collect();
    }
  }
  el('htDemo').onclick();
  edit('htHi','2');assert.equal(read(),null);
  el('htDemo').onclick();
  edit('htPeak','0.0033333333');assert.equal(read(),null);
  el('clear').onclick();assert.equal(read(),null);
  go('yb');
  assert.equal(read().predictions[0].A,'separable');
  assert.equal(read().predictions[1].A,'entangled');
  assert.equal(read().predictions[1].B,'separable');
  for(let t=0;t<7;t++){
    select('ybTemp',t);
    for(let f of [0,500,1500,1799,1800,1878,2050,2130,2800,3500,4000,5000,7000,8000]){
      signal('ybField','input',{value:String(f)});
      assert.equal(read().field_T,(f/1000).toFixed(3));
      for(const m of read().predictions){
        for(const label of ['A','B']){
          const v=m.boundaries[label],b=f/1000;
          const hit=v&&b>=Number(v.enter_T[1])&&b<=Number(v.leave_T[0]);
          assert.equal(m[label],hit?'separable':'entangled');
        }
      }
    }
  }
  el('ybCold').onclick();
  assert.equal(read().predictions[0].A,'separable');
  assert.equal(read().predictions[1].B,'entangled');
  el('ybWarm').onclick();assert.equal(read().temperature_K,'1.2');
  go('phase-pair');
  assert.equal(read().sign,'positive');
  for(let sample of ['ryFitA','ryFitB']){
    el(sample).onclick();
    for(let i=0;i<12;i++){edit('ryErrLo',String(-i/2));edit('ryErrHi',String(i/2));collect()}
    assert.equal(read().sign,'unresolved');
  }
  el('ryFitB').onclick();assert.equal(read().sign,'negative');
  edit('ryGainLo','0');assert.equal(read(),null);
  go('one-axis');
  assert.equal(read().cap_holds,false);
  assert.equal(read().maximum_negativity[1],'0.015831239518');
  for(let x=0;x<7;x++){
    edit('avCZ',String((30+x*2)/100));
    for(let c of ['0','.000000001','.01','.1','.5']){edit('avN',c);collect()}
  }
  el('avSafe').onclick();assert.equal(read().all_original_pairs_separable,true);
  edit('avY','1');assert.equal(read(),null);
  el('avExample').onclick();edit('avN','');assert.equal(read(),null);
  go('revival');
  assert.equal(read().loss_and_return,'0.737478729546');
  for(let cfg=0;cfg<4;cfg++)for(let j=0;j<8;j++){
    select('rvSetup',cfg);select('rvCost',j);
    for(let mode=0;mode<4;mode++){
      select('rvPath',mode);
      for(let distance of ['0','.05','.99']){
        edit('rvTV',distance);collect();
        assert.equal(read().loss_and_return,mode<2?read().matched:'0.000000000000');
        if(distance==='0')assert.equal(read().matched,run('ref.yb.endpoints['+(cfg*8+j)+'].lower'));
      }
    }
  }
  edit('rvAr','.5');assert.equal(read(),null);
  select('rvCost',3);edit('rvA0','');assert.equal(read(),null);
  select('rvCost',2);edit('rvBr','.5');assert.equal(read(),null);
  select('rvCost',2);edit('rvTV','1.1');assert.equal(read(),null);
  go('plateau');
  assert.equal(read().selected.entangled_rung_fraction_lower,'0.3867772122');
  for(let t=0;t<3;t++)for(let d=0;d<5;d++)for(let v=0;v<10;v++){
    select('pGroup',t);select('pCost',d);select('pMax',v);collect();
    assert.equal(read().input.geometry,'bulk-even');
    assert.equal(read().selected.status,v===9?'open':Number(read().selected.entangled_rung_fraction_lower)>0?'entangled rungs required':'open');
  }
  go('shapes');
  assert.equal(read().selected.status,'independent legs excluded');
  assert.equal(read().selected.even_ratio_strictly_below,'0.04341144699181');
  for(const t of ['.10','.50','1.50','10'])for(const v of ['0','.03','.04341','.04342','.3','1']) {
    edit('sTemp',t);edit('sEven',v);collect();
  }
  el('sCold').onclick();
  assert.equal(read().selected.status,'independent legs excluded');
  el('sWarm').onclick();
  assert.equal(read().selected.status,'open');
  edit('sOdd','');assert.equal(read(),null);
  el('sCold').onclick();
  edit('sError','1');assert.equal(read(),null);
  edit('sError','.02');edit('sO','.000000001');assert.equal(read().selected.leg_ceiling_upper_meV,null);
  collect();
  go('interval');
  assert.equal(read().selected.genuine_weight_lower,'0.24138466013172');
  for(let type=0;type<2;type++){
    select('wType',type);
    for(let j=0;j<8;j++)for(let size of [2,5,6]){
      select(type?'wMiss':'wXX',j);select('wSize',size);collect();
    }
  }
  go('ising');
  assert.equal(read().genuine_weight_lower,'0.461594352355');
  const isingInputs=[];
  for(const f of [0,1])for(let t=0;t<23;t++){
    select('iField',f);select('iTemp',t);
    for(let size=0;size<6;size++){
      select('iSize',size);
      const r=read(),limit=r.through;
      assert.equal(r.status==='genuinely entangled',limit===null||BigInt(limit)>=BigInt(r.interval_sites));
      if(r.biseparable_from)assert.equal(r.status==='biseparable',BigInt(r.biseparable_from)<=BigInt(r.interval_sites));
      if(width===1440&&process.argv[3])isingInputs.push(r);
    }
  }
  if(isingInputs.length)writeFileSync(join(process.argv[3],'atlas-ising.json'),JSON.stringify(isingInputs));
  select('iSize',4);
  select('iTemp',17);assert.equal(read().temperature_label,'7 K');
  assert.equal(read().status,'biseparable');
  assert.equal(read().pair_test.at_one,'entangled');
  select('iTemp',18);assert.equal(read().pair_test.at_one,'open');
  select('iTemp',19);assert.equal(read().pair_test.at_one,'separable');
  select('iTemp',11);assert.equal(read().pair_test.at_two,'entangled');
  select('iField',0);assert.equal(read().pair_test.at_two,'separable');
  if(crossInputs.length)writeFileSync(join(process.argv[3],'atlas-caloric.json'),JSON.stringify(crossInputs));
  go('guide');
  assert.match(el('main').textContent,/Thirteen materials/);
  assert.equal(document.querySelectorAll('#materials a').length,12);
  go('bad-route');
  assert.equal(run('route'),'dimpy');
}
assert.deepEqual(failures,[]);
console.log('PASS 50 views, 150 plateau tolerances, 25 channel tests, 48 input designs and 276 intervals, 98 field settings, 384 bond sweeps, 35 one-axis caps, 24 spatial contrasts, 72 cut contrasts, 720 scan settings, 238 two-site queries, 78 field windows, 240 copper-chain comparisons, 180 doublet budgets, 136 pair spread choices, 72 local dimer intervals, 72 series comparisons, three count windows, 62 Ge calibrations, 51 diagonal floors, 101 reversal tests, seven cycle sizes, 12 isotope profiles and preparations, calibrated repeat intervals, 225 phase designs, hidden-pattern boundary counts, both photon explanations, 36 thermal dimer settings, 30 sweep calibrations, 12 fields, quartet and phase-tag tools, 55 diamond placements and angles, 91 inverse temperatures, 84 occupancy cases, 17 matching poles, both probe strategies, 126 peak sensitivities, 77 dimer cuts, twenty measurement tools, export data and fallback route at three figure widths');
