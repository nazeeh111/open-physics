'use strict';
const byId=id=>document.getElementById(id), fmt=x=>Math.round(x).toLocaleString('en-US'), p1=x=>(100*x).toFixed(1)+'%',f=(x,n=2)=>x.toFixed(n);
const ui=(id,v)=>{byId(id).innerHTML=v},choice=id=>+byId(id).value,seq=(n,F)=>Array.from({length:n},(_,i)=>F(i));
const ink='#111111',second='#606060',grey='#999999',dark='#343434';
const nav=[['pilot','Source selection'],['rotation','Gradient noise'],['cycle','Ordered buffers'],['label','Label order'],['response','Reversed words'],['reflection','Symmetric task'],['relay','Rotating axes'],['spin','Magnetic pulses']];
let active,redraw=()=>{};
function select(id,label,options,index=0){
 const el=document.createElement('label');el.htmlFor=id;el.textContent=label;
 const menu=document.createElement('select');menu.id=id;
 options.forEach((v,j)=>menu.add(new Option(v,j,false,j===index)));
 menu.onchange=()=>redraw();el.append(menu);byId('controls').append(el);
}
function slide(id,label,n,start){
 const el=document.createElement('div');el.className='slider';
 el.innerHTML='<label for="'+id+'">'+label+'</label><input type="range" id="'+id+'" min="0" max="'+n+'" value="'+start+'"><output id="'+id+'value" for="'+id+'"></output>';
 byId('picker').append(el);byId(id).oninput=()=>redraw();
}
function intro(folio,title,text,foot){
 byId('folio').textContent=folio;byId('title').textContent=title;byId('deck').textContent=text;
 byId('footer').textContent=foot;
}
function stats(rows){ui('stats',rows.map(([k,v])=>'<div class="stat"><span>'+k+'</span><strong>'+v+'</strong></div>').join(''))}
function legend(items){ui('legend',items.map(([k,col,d])=>'<span><i class="'+(d?'dash':'')+'" style="--series:'+col+'"></i>'+k+'</span>').join(''))}
function table(head,rows,index=-1){
 return '<table><thead><tr>'+head.map(t=>'<th scope="col">'+t+'</th>').join('')+'</tr></thead><tbody>'+rows.map((q,i)=>'<tr'+(i===index?' class="selected"':'')+'>'+q.map((v,j)=>j?'<td>'+v+'</td>':'<th scope="row">'+v+'</th>').join('')+'</tr>').join('')+'</tbody></table>'
}
function chart(o){
 const W=Math.max(240,Math.floor(byId('figure').getBoundingClientRect().width)),mob=W<540;
 const L=mob?44:60,T=20,H=mob?280:324,right=W-16,B=H-44;
 const X=x=>L+(right-L)*(x-o.x[0])/(o.x[1]-o.x[0]),Y=y=>B-(B-T)*(y-o.y[0])/(o.y[1]-o.y[0]);
 let svg='<svg viewBox="0 0 '+W+' '+H+'" role="img" aria-label="'+o.label+'"><defs><clipPath id="view"><rect x="'+(L-2)+'" y="'+(T-2)+'" width="'+(right-L+4)+'" height="'+(B-T+4)+'"/></clipPath></defs>';
 const line=(a,b,c,d,col,width=1,dash='')=>svg+='<line x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+d+'" stroke="'+col+'" stroke-width="'+width+'" stroke-dasharray="'+dash+'"/>';
 const text=(x,y,t,a='middle',cl='')=>svg+='<text x="'+x+'" y="'+y+'" text-anchor="'+a+'" class="'+cl+'">'+t+'</text>';
 const path=points=>points.map(([x,y],i)=>(i?'L':'M')+X(x).toFixed(2)+','+Y(y).toFixed(2)).join(' ');
 if(o.shade)svg+='<rect x="'+L+'" y="'+T+'" width="'+Math.max(0,X(o.shade)-L)+'" height="'+(B-T)+'" fill="#ededed"/>';
 o.yticks.forEach(t=>{line(L,Y(t),right,Y(t),'#e3e3e3');text(L-8,Y(t)+4,o.yfmt?o.yfmt(t):t,'end')});
 const ticks=mob&&o.xticks.length>=5?o.xticks.filter((v,i)=>i%2===0):o.xticks;
 ticks.forEach((t,i)=>{const pos=X(t);text(Math.min(W-18,pos),B+18,o.xfmt?o.xfmt(t):t)});
 text((L+right)/2,H-3,o.xlabel);
 svg+='<g clip-path="url(#view)">';
 if(o.band)svg+='<path d="'+path(o.band[0].concat(o.band[1].slice().reverse()))+'Z" fill="#e6e6e6" opacity=".8"/>';
 if(o.level!=null)line(L,Y(o.level),right,Y(o.level),'#7f7f7f',1.2,'4 4');
 for(const l of o.lines){
  if(l.points.length>1)svg+='<path d="'+path(l.points)+'" fill="none" stroke="'+l.col+'" stroke-width="'+(l.width||2.4)+'" stroke-linecap="round" stroke-linejoin="round" stroke-dasharray="'+(l.dash?'6 5':'')+'"/>';
  if(l.dots)for(const [x,y] of l.points)svg+='<circle cx="'+X(x)+'" cy="'+Y(y)+'" r="2.8" fill="'+l.col+'"/>';
 }
 if(o.marks)for(const [x,y,col] of o.marks){
   line(X(x),B,X(x),Y(y),col,1.2,'3 4');
   svg+='<circle cx="'+X(x)+'" cy="'+Y(y)+'" r="4.5" fill="white" stroke="'+col+'" stroke-width="2.5"/>';
 }
 svg+='</g>';
 if(o.note)text(L+8,T+13,o.note,'start','annotate');
 line(L,B,right,B,'#a5a5a5');svg+='</svg>';ui('figure',svg)
}
const points=(x,y)=>x.map((v,i)=>[v,y[i]]);
function evenly(n){return seq(5,i=>n*i/4)}
function trajectoryChart(x,rows,label,xlabel,range=[0,1],level=null,band=null){
 const top=x.at(-1),lo=range[0],hi=range[1];
 const lines=rows.map(([y,col,dash,width])=>({points:points(x,y),col,dash,width:width||2.1}));
 const ys=seq(5,i=>lo+(hi-lo)*i/4);
 chart({x:[0,top],y:[lo,hi],xticks:evenly(top),xfmt:t=>top<.1?f(t,3):f(t,top>25?0:1),yticks:ys,
  yfmt:v=>f(v,hi-lo<.15?3:2),label,xlabel,lines,level,band});
}
function rotation(){
 const set=source.rotation;
 intro('41  /  Variance experiment','Does the noise move the hidden direction?',
 'All models begin with signed cosine 0.25. Compare the drift forecast with one that includes the change in direction caused by the fluctuations.',
 'The initial overlap was supplied for this test. It measures the dynamics of a seeded hidden state. The grey band describes individual paths, while the observed line is a mean.');
 select('case','Dimension, step and channel',set.map(c=>'d '+c.d+' · '+c.step+' · δ '+f(c.delta)),12);
 redraw=()=>{
  const c=set[choice('case')],d=c.diffusion.at(-1),v=c.observed.at(-1);
  const band=[0,1].map(j=>points(c.x,c.bands.map(q=>q[j])));
  stats([['Drift endpoint',f(c.drift.at(-1),3)],['Diffusion endpoint',f(d,3)],['Observed mean',f(v,3)]]);
  legend([['Observed',ink],['Diffusion',second,true],['Drift',grey]]);
  trajectoryChart(c.x,[[c.observed,ink],[c.diffusion,second,true],[c.drift,grey,false,1.5]],'Signed cosine','Time in squared steps',[-1,1],0,band);
  ui('explain','Each point averages '+c.n+' trained networks. The signed cosine tracks the orientation of the hidden row difference. Magnitude and sign can lead to different conclusions.');
  ui('details',table(['Time','Drift','Diffusion','Observed'],[0,10,20,30,40,50].map(j=>[f(c.x[j],3),f(c.drift[j],4),f(c.diffusion[j],4),f(c.observed[j],4)])));
 };
}
function cycle(){
 const set=source.cycle;
 intro('45  /  Transfer from affine networks','Can the order of a buffer change transfer?',
 'The task asks whether two fresh examples have matching hidden signs. The predictor uses the difference of two hidden responses. A constant guess would average 50%.',
 'Each arm receives the same sample budget. The direct rank-one estimator uses a separate update rule. The ordering procedure has access to the current buffer.');
 select('case','Dimension',set.cells.map(c=>'d '+c.d),2);
 select('compare','Compare cycles with',set.labels.slice(1),0);
 redraw=()=>{
  const c=set.cells[choice('case')],k=choice('compare')+1;
  stats([['Cycles',p1(c.score[0].at(-1))],['Comparison',p1(c.score[k].at(-1))],['Sets',c.n]]);
  legend([['Cycles',ink],[set.labels[k],second,true]]);
  trajectoryChart(c.x,[[c.score[0],ink],[c.score[k],second,true]],'Pair accuracy','Completed buffers',[.48,1],.5);
  ui('explain','Each buffer contains '+fmt(c.B)+' examples. Hit counts use the first recorded squared cosine of at least 0.35. The table gives the population pair accuracy at completion.');
  ui('details',table(['Rule','Hits','Final accuracy'],set.labels.map((name,i)=>[name,c.hit[i]+' / '+c.n,p1(c.score[i].at(-1))]),k));
 };
}
function label(){
 const set=source.label;
 intro('46  /  Nonlinear prediction','Which part of the label distribution comes first?',
 'Choose a teacher and compare mean prediction error with the conditional flow. The first 150 checks use a single buffer split by label magnitude. Later examples arrive in their original order.',
 'The nonlinear activation was supplied to the learner. Its direction and coefficients were trained. The direct estimator uses the known sign of a label contrast. The table counts final errors no greater than 0.10.');
 select('case','Task',set.cells.map(c=>'d '+c.d+' · k '+c.k+' · '+c.role),3);
 select('arm','Order or estimator',set.labels,1);
 redraw=()=>{
  const c=set.cells[choice('case')],k=choice('arm');
  const y=c.mean[k],q=c.pred[k],max=Math.max(2.05,...q,...y);
  stats([['Final error',f(y.at(-1),4)],['Final signed cosine',f(c.sign[k],3)],['Successes',c.count[k]+' / '+c.n]]);
  legend([['Measured mean',ink],['Forecast',second,true]]);
  trajectoryChart(c.x,[[y,ink],[q,second,true]],'Population squared error','Check index',[0,max*1.04],.1);
  ui('explain','The full run used '+fmt(c.cap)+' examples. The two sorted orders had to access '+fmt(c.prefix)+' labels before taking the first gradient. An early crossing can save updates without saving the same number of examples.');
  ui('details',table(['Method','Mean error','At target'],set.labels.map((name,i)=>[name,f(c.mean[i].at(-1),5),c.count[i]+' / '+c.n]),k));
 };
}
function response(){
 const set=source.response;
 intro('47  /  Complementary sequences','Identical functions, different responses',
 'The input row starts with length ρ and the output weight with its reciprocal. Every displayed setting uses the same starting function within a matched set. Only layer balance, step size and order vary.',
 'One measurement is the difference of the final output projections on the hidden axis, averaged across cyclic assignments. The horizontal axis counts independent data sets. It is not training time.');
 select('case','Dimension and rate',set.cells.map(c=>'d '+c.d+' · c '+c.c),2);
 select('order','Complementary words',set.pairs.map(w=>w.join(' / ')),1);
 select('gauge','Initial length',set.gauges.map(v=>String(v)),1);
 redraw=()=>{
  const c=set.cells[choice('case')],k=choice('order'),j=choice('gauge'),v=c.mean[j][k],b=c.pred[j][k],m=Math.max(.0002,Math.abs(b),...v.map(Math.abs))*1.16;
  const err=(t)=>Math.abs(t)<.001?t.toExponential(2):f(t,5);
  stats([['Predicted contrast',err(b)],['Observed contrast',err(v.at(-1))],['Data sets',c.n]]);
  legend([['Running mean',ink],['Forecast',second,true]]);
  const x=seq(c.n,i=>i+1);
  const lines=[{points:points(x,v),col:ink},{points:[[0,b],[c.n,b]],col:second,dash:true}];
  chart({x:[0,c.n],y:[-m,m],xticks:evenly(c.n),yticks:[-m,0,m],yfmt:t=>t===0?'0':Math.abs(t)<.01?t.toExponential(0):f(t,2),label:'Order contrast',xlabel:'Independent data sets',lines,level:0});
  ui('explain','Each pair sees the identical examples once. A positive contrast means the first word ends with a larger signed output projection. Compare the two rates at ρ = 0.8 for ABBA, or at ρ = 0.65 for the longest pair.');
  ui('details',table(['Length','Forecast','Mean','95% interval'],set.gauges.map((g,i)=>[g,err(c.pred[i][k]),err(c.mean[i][k].at(-1)),'['+err(c.ci[0][i][k])+', '+err(c.ci[1][i][k])+']']),j));
 };
}
function incidence(key){
 const set=source[key],spinTest=key==='spin',tilt=key==='relay';
 const name=spinTest?'50  /  Mean-field spins':tilt?'49  /  Hidden plane':'48  /  Even target';
 const label=spinTest?'What changes when the oblique field returns?':tilt?'Can a hidden direction survive a rotation?':'How much of the initial fluctuation survives?';
 const cap=spinTest?'All schedules spend equal total time on each of four axes. The event is first passage of magnetization norm 0.35. The finite Gaussian forecast follows the growing components at block ends.':tilt?'The event is first passage of a squared projection of 0.25 into a hidden plane. The input population, label distribution and first two unconditional gradient moments agree across angles.':'The target has reflection symmetry. The event is first passage below a population squared error of 0.10. The forecast for growth last includes the noise carried through the contracting part.';
 intro(name,label,cap,spinTest?'Each step replaces one spin in the interacting population. The approximation can miss passages within a block. Endpoint success is counted separately.':'Full-vector cells share inputs across orders at fixed geometry. Larger cells share innovations in moving coordinate frames, giving each path its exact law with a different coupling.');
 select('case',spinTest?'Spin count':'Dimension',set.cells.map(c=>fmt(c.d)+(spinTest?' spins':c.full?' · full vectors':' · reduced paths')),set.cells.length-1);
 select('arm','Schedule',set.labels);
 select('reveal','Display',['Show measured outcomes','Forecast only']);
 redraw=()=>{
  const c=set.cells[choice('case')],arm=choice('arm'),show=choice('reveal')===0,k=c.which.indexOf(arm);
  const lines=[],keys=[];
  if(k>=0){lines.push([c.pred[k],second,true]);keys.push(['Forecast',second,true])}
  else {lines.push([c.pred[0],second,true]);keys.push(['Reference forecast',second,true])}
  if(arm===0&&c.other){lines.push([c.other,grey,false,1.8]);keys.push([spinTest?'Leading order':'New noise only',grey])}
  if(show){lines.push([c.measured[arm],ink]);keys.push(['Observed',ink])}
  stats([['Forecast',k<0?'Reference only':p1(c.pred[k].at(-1))],['Ever reached',show?p1(c.first[arm]/c.n):'Hidden'],['At deadline',show?p1(c.end[arm]/c.n):'Hidden']]);
  legend(keys);
  trajectoryChart(c.x,lines,'Cumulative passage probability',spinTest?'Sweeps':'Updates / d',[0,1],.5);
  ui('explain',fmt(c.n)+' independent sets, each observed for '+fmt(c.T)+(spinTest?' single-site updates.':' examples.')+(k<0?' The displayed forecast is for '+set.labels[0]+'. The selected control has no separate locked probability curve.':'')+' A first hit counts even if the system later falls below the required performance.');
  const fields=['Schedule','Forecast','First hit','At end'];
  ui('details',table(fields,set.labels.map((w,j)=>{const q=c.which.indexOf(j);return [w,q<0?'—':p1(c.pred[q].at(-1)),show?c.first[j]+' / '+c.n:'Hidden',show?c.end[j]+' / '+c.n:'Hidden']}),arm));
 };
}
function reflection(){incidence('reflection')}
function relay(){incidence('relay')}
function spin(){incidence('spin')}

function pilot(){
 const set=source.pilot;
 intro('51  /  Source selection','Can a pilot predict which training source will work?',
 'Choose a pilot design and reveal how often its preferred source was the useful one. Points group independent sets in order of increasing forecast confidence. The diagonal shows perfect calibration.',
 'The compressed cells test source selection alone. In the three full-vector cells two fresh learners were trained on each source. Both learners shared the same pilot decision. A group of predictions is one bin in the table.');
 select('case','Dimension, degree and probes',set.map(c=>'d '+fmt(c.d)+' · k '+c.k+' · N '+fmt(c.N)),4);
 select('design','Source probes',['One source','Split equally']);
 select('reveal','Display',['Forecast only','Reveal outcomes']);
 redraw=()=>{
  const c=set[choice('case')],h=c.fields[choice('design')],show=choice('reveal')===1;
  stats([['Mean confidence',p1(h.mean)],['Correct source',show?p1(h.rate):'Hidden'],['Brier score',show?f(h.brier,4):'Hidden']]);
  const lines=[{points:[[.5,.5],[1,1]],col:grey,dash:true,width:1.4}];
  const pts=points(h.model,h.actual);
  if(show)lines.push({points:pts,col:ink,dots:true,width:1.2});
  const marks=show?[]:h.model.map(x=>[x,x,ink]);
  legend([[show?'Measured frequency':'Forecast confidence',ink],['Calibration line',grey,true]]);
  chart({x:[.48,1.02],y:[0,1.03],xticks:[.5,.6,.7,.8,.9,1],yticks:[0,.25,.5,.75,1],yfmt:p1,xfmt:p1,label:'Selection probability and calibration',xlabel:'Mean confidence in each group',lines,marks});
  ui('explain',fmt(c.n)+' '+(c.full?'full-vector sets':'compressed sets')+' with '+fmt(c.a)+' source and '+fmt(c.b)+' target probes each. '+(show?'For comparison, the one-source pilot direction by itself scored '+p1(c.pilot)+' on the target.':'The forecast was locked separately. Hiding outcomes here is only a display option.'));
  ui('details',table(['Group','Sets','Predicted','Observed'],h.size.map((n,j)=>[j+1,n,p1(h.model[j]),show?p1(h.actual[j]):'Hidden'])));
 };
}
function enter(){
 const id=location.hash.slice(1),idx=Math.max(0,nav.findIndex(v=>v[0]===id));active=nav[idx][0];
 ui('nav',nav.map(([key,word],i)=>'<a href="#'+key+'" '+(i===idx?'aria-current="page"':'')+'><span>'+String(i+1).padStart(2,'0')+'</span>'+word+'</a>').join(''));
 for(const key of ['controls','picker','figure','details','legend','stats'])ui(key,'');
 ({rotation,cycle,label,response,reflection,relay,spin,pilot})[active]();
 redraw();window.scrollTo(0,0);
 const tab=document.querySelector('nav [aria-current]');const n=byId('nav');
 if(tab.offsetLeft<n.scrollLeft||tab.offsetLeft+tab.offsetWidth>n.scrollLeft+window.innerWidth)n.scrollLeft=Math.max(0,tab.offsetLeft-80);
}
window.addEventListener('hashchange',enter);window.addEventListener('resize',()=>redraw());enter();
