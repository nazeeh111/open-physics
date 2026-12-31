/* All data here are exports from the volume-corrected binary proof. */
const layerTable=JSON.parse(document.querySelector('#layersDb').textContent);
function layerModel(bits){
  let L=[[1,0,0],[0,2,0],[0,0,2]],sites=[],byCell=[],flat=[],tags=[];
  let X=0,Y=0,Z=0,start=0,top=0,bottom=0;
  const bit=j=>Number(bits[(j+bits.length)%bits.length]);
  for(let j=0;j<bits.length;j++){
    let w=0;for(let p=-3;p<=3;p++)w=2*w+bit(j+p);
    let ids=layerTable.plane[w],h=1-(bit(j)+bit(j+1))/8;
    const rot=([x,y,z])=>j%2?[y,x,z]:[y,z,x];
    if(j%2)X+=bit(j);else Z+=bit(j);
    function make(id,offset){
      let [dy,dz,dx]=rot(offset),ctr=[Y+dy, (Z+dz+2.5)%2-.5, (X+dx+2.5)%2-.5];
      let row=[];
      sites.push(ctr);tags.push(j+1);
      for(let [c,...ring] of layerTable.models[id]){
        let n=ring.length;
        if(j%2)ring.reverse();
        row.push({start,t:[0,0,0],n,side:1});
        for(let i=0;i<n;i++)for(let v of [c,ring[i],ring[(i+1)%n]])flat.push(...V3.plus(ctr,rot(v)));
        start+=n;
      }
      byCell.push(row)
    }
    make(ids[0],[0,0,-.5]);make(ids[1],[0,0,.5]);
    if(!bit(j))make(ids[2],[1,0,0]);
    make(layerTable.gaps[2*w+bit(j+4)],[1,h/2,1]);
    const [lo,err]=layerTable.areas[w];bottom+=lo;top+=lo+err;
    Y+=h
  }
  L[0]=[Y,Z%2,X%2];
  return {L,sites,byCell,flat,tags,top:top/1e12/sites.length,bottom:bottom/1e12/sites.length}
}
function switchBits(s){
  return '<div class="bits">'+[...s].map((b,i)=>'<button aria-pressed="'+(b==='1')+'" class="'+(b==='1'?'current':'')+'" data-toggle="'+i+'" aria-label="Change layer '+(i+1)+'">'+b+'</button>').join('')+'</div>';
}
