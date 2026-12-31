/* z displacement of one material knot, repeated in physical order by Bloch phase. */
const blocksOnScreen = period => period>12 ? 4 : period;
function envelope(s){
  const w=waves[s.w],m=w.period,o=s.start||0, W=476;
  const x=i=>17+W*i/m,y=i=>48-36*(s.amplitude/.24)*(w.re[8]*Math.cos(tau*(s.phase+i/m))-w.im[8]*Math.sin(tau*(s.phase+i/m)));
  let pts=Array.from({length:129},(_,i)=>x(i*m/128).toFixed(2)+','+y(i*m/128).toFixed(2)).join(' ');
  const rect='<rect x="'+x(o)+'" y="5" width="'+Math.max(2,x(4)-17)+'" height="80" fill="#e5b05e" opacity=".42"/>';
  let items=Array.from({length:4},(_,j)=>'<circle r="2.5" fill="#9d5206" cx="'+x(o+j)+'" cy="'+y(o+j)+'"/>').join('');
  return '<svg viewBox="0 0 510 109" role="img" aria-label="One spatial cycle of vertical displacement, with four visible blocks in amber">'+rect+
     '<path d="M17 48H493" stroke="#cadcda"/><polyline fill="none" stroke="#156979" stroke-width="2.4" points="'+pts+'"/>'+items+
     '<g fill="#425d59" font-size="12"><text x="17" y="100">1</text><text x="255" y="100" text-anchor="middle">Block in cycle</text><text x="493" text-anchor="end" y="100">'+m+'</text></g></svg>';
}
function overview(){
  const g=$('#envelope');
  if(cfg.tab!=='motion'||waves[cfg.w].period<=12||cfg.selected>=0||!g)return;
  g.innerHTML=envelope(cfg)
}
