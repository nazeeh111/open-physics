/* The polygons, lifted walks and paired histograms come from wheels.py.
   A projected site stands for a chamber, not a cross-section of its wall. */
const wheelData=/*WHEEL_DATA*/;
const wheelNames=['Aligned','Shifted'];
const isWheels=()=>cfg.tab==='stacks'&&cfg.stack==='wheels';
const wheelDecimal=x=>String(x).replace(/(\d{15})$/,'.$1');
let wheelDepth=0;

function wheelMap(side,depth){
  const {periods:[a,b],centers,path}=wheelData.plans[side];
  const w=depth?150:560,h=depth?132:514;
  const origin=path[0][1]+(depth ? .81 : 0);
  const project=([x,y])=>[100*x,100*(origin-y)].map(u=>+u.toFixed(3));
  const points=path.slice(0,depth+1);
  const title=wheelNames[side]+(depth?' walk. Face counts '+points.map(p=>p[3]).join(', '):' tiling. Gold wheels turn by 30 degrees.');
  let svg='<svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="'+[-w,-h,2*w,2*h].join(' ')+'"><title>'+title+'</title>';
  const clip='wheelCrop'+side;
  svg+='<defs><clipPath id="'+clip+'"><rect x="'+(-w)+'" y="'+(-h)+'" width="'+(2*w)+'" height="'+(2*h)+'"/></clipPath></defs>'+
    '<g clip-path="url(#'+clip+')">';
  // Unroll the triangular lattice. The two periods differ by one horizontal
  // wheel step in their second vector. Gaps are the white triangles.
  svg+='<g fill="none" stroke-linejoin="round" stroke-width="'+(depth?1.1:2.9)+'">';
  for(let i=-2;i<=2;i++)for(let j=-1;j<=2;j++)for(const [u,v,turned] of centers){
    const [x,y]=project([u+i*a[0]+j*b[0],v+i*a[1]+j*b[1]]);
    if(Math.abs(x)>w+187||Math.abs(y)>h+187)continue;
    const colors=turned?['#ffd989','#efac44','#fff1d1']:['#d1ece8','#7dc2bc','#e6f5f1'];
    svg+='<g transform="translate('+x+' '+y+')" stroke="'+(turned?'#99591b':'#357775')+'">';
    wheelData.fills[turned].forEach((poly,k)=>{
      const xy=poly.map(([x,y])=>(x*100).toFixed(3)+','+(-y*100).toFixed(3));
      svg+='<polygon points="'+xy.join(' ')+'" fill="'+colors[k%3]+'"/>';
    });
    svg+='</g>';
  }
  svg+='</g>';
  if(depth){
    // Keep the tiling legible behind the cell sites. The route starts at
    // the marked edge midpoint. The first neighbor lies above this plane.
    svg+='<rect x="-150" y="-132" width="300" height="264" fill="white" opacity=".36"/>';
    const xy=points.map(p=>project(p).join(',')).join(' ');
    for(const [color,width] of [['white',9],['#153d40',4]])
      svg+='<polyline points="'+xy+'" stroke="'+color+'" stroke-width="'+width+'" fill="none"/>';
    points.forEach((p,k)=>{
      const [x,y]=project(p),end=k===depth;
      const fill=k===3?'#994b12':end?'#126575':'#143d40';
      svg+='<g transform="translate('+x+' '+y+')"><circle r="18.5" fill="'+fill+'" stroke="white" stroke-width="2.6"/>'+
        '<text y="6.5" text-anchor="middle" font-size="19" font-weight="600" font-family="IBM Plex Sans, sans-serif" fill="white">'+p[3]+'</text></g>';
    });
  }else{
    const [x,y]=project(path[0]);
    svg+='<circle cx="'+x+'" cy="'+y+'" r="24" stroke="white" stroke-width="9" fill="#143d40"/>';
  }
  return svg+'</g></svg>';
}

function wheelBars(side,depth){
  const pairs=wheelData.counts[depth-1];
  const max=Math.max(...pairs.flat());
  const pitch=384/pairs.length;
  let svg='<svg xmlns="http://www.w3.org/2000/svg" role="img" viewBox="0 0 384 58" preserveAspectRatio="none">'+
    '<title>'+wheelNames[side]+' counts per profile, on a common scale from 0 to '+max+'</title>';
  pairs.forEach((pair,i)=>{
    const y=54*pair[side]/max;
    const ink=pair[0]===pair[1]?'#287a7d':'#b46512';
    svg+='<rect x="'+(i*pitch+1.5)+'" y="'+(55-y)+'" width="'+(pitch-3)+'" height="'+y+'" fill="'+ink+'">'+
      '<title>Profile '+(i+1)+' · Aligned '+pair[0]+' · Shifted '+pair[1]+'</title></rect>';
  });
  return svg+'<path d="M0 56H384" stroke="#9cbab7" stroke-width="1.5"/></svg>';
}

function wheelReadout(depth){
  const [a,b]=wheelData.plans;
  const rows=wheelData.plans.map((plan,i)=>{
    const cells=depth?plan.shells[depth-1].map(x=>'<td>'+x+'</td>').join(''):
      '<td>['+plan.area.map(wheelDecimal).join(', ')+']</td>';
    return '<tr><th scope="row">'+wheelNames[i]+'</th>'+cells+'</tr>';
  });
  if(!depth){
    // The integers fit exactly in a Number. Subtract before rescaling.
    const lo=(b.area[0]-a.area[1])/1e5,hi=(b.area[1]-a.area[0])/1e5;
    return '<table class="areas"><caption>Certified mean full area per cell</caption>'+rows.join('')+'</table>'+
      '<div><h3>A small difference in area</h3><p>For these two curved foams, shifting adds ('+lo.toFixed(5)+' to '+hi.toFixed(5)+') × 10⁻¹⁰ per cell. Follow the wall crossings to find where the neighbors change.</p></div>';
  }
  const shell='<table class="shells"><caption>Cells exactly '+depth+(depth===1?' wall':' walls')+' from the marked cell</caption>'+
    '<thead><tr><th>Faces</th><th>12</th><th>14</th><th>15</th></tr></thead><tbody>'+rows.join('')+'</tbody></table>';
  const title=['','All eight profiles match','All 16 neighborhood types match','Six cells remain unpaired on each side'][depth];
  const result=['','The first test records how faces fit around the starting cell and how many faces each neighbor has.',
    'The 61 cells around each marked site fit together in the same way, including the starting cell. The test compares the order of faces and all shared walls.',
    'The path ends at a 14-face cell in the aligned foam and a 15-face cell in the shifted foam. The third test finds two profiles unique to the shifted foam.'][depth];
  return shell+'<div><h3>'+title+'</h3><p>'+result+'</p></div>';
}

function showWheels(depth){
  wheelDepth=depth;
  const counts=wheelData.counts[depth-1];
  $('#name').textContent='Dodecagon turns';
  $('#lede').textContent=depth?
    'Follow the path up the map. Each step crosses one wall in the 3D foam. Each number gives the face count of a cell.':
    'Gold marks a 30° turn inside a fixed rim. In the shifted pattern, every other gold row moves one place along the triangular grid.';
  $('#mLabel').textContent=depth?'Cells paired by this test':'Cells per repeat';
  $('#mValue').textContent=depth?counts.reduce((n,[x,y])=>n+Math.min(x,y),0)+' / 388':'388';
  for(let k=0;k<=3;k++){
    const btn=$('#wheel'+k);
    btn.setAttribute('aria-pressed',k===depth);btn.className=k===depth?'current':'';
    btn.onclick=()=>showWheels(k);
  }
  $('#wheelMaps').innerHTML=wheelNames.map((name,i)=>{
    const profiles=depth?'<span>'+counts.filter(p=>p[i]).length+' profiles</span>':'';
    return '<figure><figcaption>'+name+profiles+'</figcaption><div class="wheelMap">'+wheelMap(i,depth)+'</div>'+
      (depth?'<div class="wheelBars">'+wheelBars(i,depth)+'</div>':'')+'</figure>';
  }).join('');
  $('#wheelNote').textContent=depth?
    'Each bar counts starting cells with one profile. Compare bars in the same position.'+(depth===3?' Gold marks unequal counts.':''):
    'Each wheel contains six squares and twelve triangles. The dark dots mark the starting cells.';
  $('#readout').innerHTML=wheelReadout(depth);
}

function saveWheels(){
  const d=wheelDepth;
  let svg='<svg xmlns="http://www.w3.org/2000/svg" width="1300" height="800" viewBox="0 0 1300 800" font-family="sans-serif" fill="#112826">'+
    '<rect width="1300" height="800" fill="white"/><text x="40" y="48" font-size="27">Dodecagon turns · '+(d?d+' wall crossing'+(d>1?'s':''):'388 cells per repeat')+'</text>';
  for(let i=0;i<2;i++){
    const x=40+i*640;
    svg+='<text x="'+x+'" y="99" font-size="23">'+wheelNames[i]+'</text>'+
      wheelMap(i,d).replace('<svg ','<svg x="'+x+'" y="120" width="580" height="520" ');
    if(d)svg+=wheelBars(i,d).replace('<svg ','<svg x="'+x+'" y="656" width="580" height="62" ');
    else svg+='<text x="'+x+'" y="692" font-size="22">Mean full area ['+wheelData.plans[i].area.map(wheelDecimal).join(', ')+']</text>';
  }
  svg+='<text x="40" y="770" font-size="19">'+$('#wheelNote').textContent+'</text></svg>';
  const link=document.createElement('a');
  link.href='data:image/svg+xml;charset=utf-8,'+encodeURIComponent(svg);
  link.download='kelvin-dodecagons-'+d+'.svg';link.click();
}
