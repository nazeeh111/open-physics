// Independent checks with the full group and reverse pivot order.
// JSON numbers used here are integers. Read them directly as BigInts.
import {readFileSync} from "node:fs";
function read(name) {
  const raw = readFileSync(new URL(name, import.meta.url), "utf8");
  return JSON.parse(raw.replace(/(?<![0-9."\/])(-?[0-9]+)(?=\s*[,}\]])/g, '"$1"'));
}
function run(read, log) {
  function check(ok, arg) { if (!ok) throw Error(String(arg ?? "failed")); }
  const seq = n => Array.from({length:n}, (_,j)=>j);
  const R = seq(4);
  const mat = (n, f) => seq(n).map(i=>seq(n).map(j=>f(i,j)));
  const abs = n => n < 0n ? -n : n;
  const sum = l => l.reduce((a,b)=>a+b,0n);
  const c = (i,j) => i===j ? -1 : 1;
  const eq = (a,b) => a===b ? 1n : 0n;
  const t = a => 4*(a%4)+(a>>2);
  function perms(a) {
    if (a.length===0) return [[]];
    return a.flatMap(x=>perms(a.filter(y=>x!==y)).map(b=>[x,...b]));
  }
  const full = [];
  for (const v of perms(R)) for (const m of seq(16)) {
    const signs = R.map(i=> (m>>i)&1 ? -1 : 1);
    if (signs.reduce((a,b)=>a*b,1)<0) continue;
    const u=R.map(j=>R.map(i=>R.reduce((a,k)=>a+c(i,v[k])*signs[k]*c(k,j),0)));
    check(u.every(r=>r.reduce((a,x)=>a+Math.abs(x),0)===4));
    const w = u.map(r=>r.findIndex(x=>Math.abs(x)===4));
    const z = u.map((r,i)=>r[w[i]]/4);
    for (const swap of [0,8]) for (const tr of [0,1]) {
      const p=[], sg=[];
      for (const j of seq(16)) {
        const a = j<8 ? v:w;
        const s = j<8 ? signs:z;
        const h = a[j%4] + ((j&12)^swap^(s[j%4]<0?4:0));
        for (const i of R) for (const k of R) {
          const pos = a[i]*4+a[k];
          p.push(16*h+(tr?t(pos):pos)); sg.push(s[i]*s[k]);
        }
      }
      check(new Set(p).size===256);
      full.push([p,sg]);
    }
  }
  check(full.length===768);

  // Enumerate full orbits with a single call to every group element.
  function ids(sym) {
    const I = new Int32Array(256**2).fill(-9999);
    let used=0;
    for (const h of seq(I.length)) {
      if (I[h]!==-9999) continue;
      const i=h>>8, j=h&255;
      const orb=new Map();
      let force=false;
      function set(k,x) {
        if (orb.has(k)&&orb.get(k)!==x) force=true;
        orb.set(k,x);
      }
      for (const [p,g] of full) {
        set(256*p[i]+p[j],g[i]*g[j]);
        if (sym) set(256*p[j]+p[i],g[i]*g[j]);
      }
      if (!force) ++used;
      for (const [k,x] of orb) I[k]=force ? 0 : used*x;
    }
    check(used===(sym?90:128)); return I;
  }
  const sym=ids(true), off=ids(false);
  const at = (p,a,b) => 16*p+4*a+b;
  const sign = i => (i&4) ? -1n:1n;
  const D = [0,5,10,15];
  const cat = [0,1,4,8,9];
  function flat() {
    const doc=read("flat-price.json");
    check(doc.s==="5.19335312");
    const P=32458457n, Q=6250000n, C=BigInt(doc.scale), b=BigInt(doc.beta_units);
    check(b===519335304903736n && C===10n**14n);
    check(doc.forms.map(x=>x.length).join(",")==="52,7,15,6,11,11,6,7");
    check(doc.eq.length===48);
    const d=P*P-Q*Q, L=C*C*d;
    const v=Array(91).fill(0n);
    function add(i,j,q) {
      const id=sym[256*i+j];
      if (id) v[Math.abs(id)] += id>0?q:-q;
    }
    for (const k of seq(16)) add(k,k,-16n*C*d*b);
    for (const j of [8,9]) for (const a of R) for (const h of R)
      for (const k of R) for (const l of R)
        add(at(0,a,h), at(j,k,l), 32n*L*BigInt(c(0,j%4)*c(a,k)*c(h,l)));
    for (let k=0;k<5;++k) {
      const j=cat[k], copies=BigInt([1,6,1,4,4][k]);
      for (const a of R) for (const h of R) {
        const m=(j<8?2n*eq(a,h):BigInt(c(a,h)));
        const e=64n*Q*C*C*copies*sign(j)*m;
        add(at(0,a,0),at(j,h,j%4),P*e);
        add(at(0,a,0),at(j,j%4,h),Q*e);
      }
    }
    const fd=doc.forms.map(A=>A.map(r=>r.map(BigInt)));
    function entry(k,i,j,x) {
      if (!k) return add(i,j,x);
      const a=i>>2, h=i%4, u=j>>2, v=j%4;
      if (k<6) return add(at(0,a,u),at(cat[k-1],h,v),x);
      if (h===v) for (const z of R) add(at(0,a,z),at(0,u,z),x);
      for (let p=8*(k-6);p<8*(k-5);p++)
        add(at(0,a,u),at(p,h,v),-x);
    }
    for (const k of seq(fd.length)) for (const r of fd[k]) {
      check(r.length===(k===0?256:16));
      const l=seq(r.length).filter(j=>r[j]!==0n);
      for (const i of l) for (const j of l) entry(k,i,j,r[i]*r[j]*d);
    }
    for (let a=0;a<48;a++) for (const j of D)
      entry([2,3,6][a>>4],a%16,j,-BigInt(doc.eq[a])*C*d);
    const residual=sum(v.map(abs));
    check(residual*10n**8n < 3n*L);
    check(16n*(P*C-b*Q)*L>residual*Q*C);
    return {P,Q,b,C,residual,L};
  }

  // Multiply each Schur complement by a fixed power of two at entry.
  // Round the amount subtracted to the nearest integer and deduct the
  // dimension on the diagonal. This preserves a lower bound.
  function pivots(B, kernel) {
    let n=B.length;
    for (let i=0;i<n;i++) for(let j=i+1;j<n;j++) check(B[i][j]===B[j][i]);
    if (kernel) {
      for (const r of B) check(sum(D.map(i=>r[i]))===0n);
      n--;
    }
    const a=seq(n).map(i=>seq(i+1).map(j=>B[i][j]<<16n));
    for(let k=n-1;k>=0;--k) {
      const u=a[k], p=u[k];
      check(p>0n, 'pivot '+k);
      for(let i=0;i<k;i++) {
        const r=a[i];
        if(u[i]!==0n) for(let j=0;j<=i;j++) {
          const v=u[i]*u[j];
          r[j]-= (v>0n?v+(p>>1n):v-(p>>1n))/p;
        }
        r[i]-=BigInt(k);
      }
    }
  }
  function lower(name, magnitudes, P, Q) {
    const doc=read(name), y=doc.columns.map(BigInt), n=16*magnitudes.length;
    check(y.length===(n===16?90:308));
    check(doc.levels.join(",")===(n===16?"1":"1,1/3"));
    const m=BigInt(doc.private);
    check(m===16n*10n**18n);
    const G=mat(16*n,(i,j)=>{
      if ((i>>8)>(j>>8)) [i,j]=[j,i];
      const k=(i%256)*256+(j%256);
      const a=(i>>8)===(j>>8)?sym[k]:off[k];
      const offset=i>=256?218:j>=256?90:0;
      const t=a===0?0n:y[offset+Math.abs(a)-1]; return a<0?-t:t;
    });
    const h=seq(n).map(p=>mat(4,(i,j)=>sum(R.map(a=>G[at(p,i,a)][at(p,j,a)]))));
    const h0=h.flat(2);
    pivots([...G.map((r,i)=>[...r,h0[i]]),[...h0,m]],false);
    const cside=p=>p>=n?p-n:((p>>3)&1);
    const side=seq(2).map(j=>seq(n).filter(x=>cside(x)===j));
    function trace(p,i,j) {
      return p<n?h[p][i][j]:m*eq(i,j)-sum(side[p-n].map(u=>h[u][i][j]));
    }
    for (const p of seq(n+2)) check(sum(R.map(i=>trace(p,i,i)))>0n);
    function part(p,a,b,q,i,j) {
      if(p<n && q<n) return G[at(p,a,b)][at(q,i,j)];
      if(p>=n) return eq(a,b)*trace(q,i,j)-sum(side[p-n].map(u=>part(u,a,b,q,i,j)));
      return eq(i,j)*trace(p,a,b)-sum(side[q-n].map(u=>part(p,a,b,u,i,j)));
    }
    let N=0n, reward=0n;
    const poly=[0n,0n,0n];
    const d=P*P-Q*Q;
    for (const p of seq(n+2)) for(const q of seq(n+2)) {
      const T=mat(16,(i,j)=>part(p,i>>2,j>>2,q,i%4,j%4));
      const s=cside(p)===cside(q);
      pivots(T,s&&p!==q);
      if(q===p) for (const i of R) for(const j of R)
        check(sum(D.map(k=>T[4*i+j][k]))===trace(p,i,j));
      if(p===n||p===n+1||q>=n) continue;
      const u=(p>>4)+(q>>4);
      const b=magnitudes[p>>4]*magnitudes[q>>4]*sign(p)*sign(q);
      const delta=reward-2n*P*d*N;
      if(p===q) N+=b*sum(R.map(i=>trace(p,i,i)));
      if (!s) for (const a of R) for (const h of R) for (const i of R) for (const j of R) {
        const f=BigInt(c(p%4,q%4)*c(a,i)*c(h,j));
        reward+=d*Q*b*f*part(p,a,h,q,i,j);
      }
      for (const a of R) for (const i of R) {
        const f=s?2n*eq(a,i):BigInt(c(a,i));
        reward+=8n*Q*Q*b*f*(P*part(p,a,p%4,q,i,q%4)+Q*part(p,a,p%4,q,q%4,i));
      }
      const count=magnitudes[p>>4]*magnitudes[q>>4];
      const gain=reward-2n*P*d*N-delta;
      check(gain%count===0n);
      poly[u]+=gain/count;
    }
    if(n===32) {
      const [c,b,a]=poly;
      check(a===-70712805856667740855229649n*640n);
      check(b*1000n===46260769930323053151195250000n*640n);
      check(c*1000000n===-7546763716059669420493636800000n*640n);
      check(a<0n);
      for(const t of [315n,340n]) check(a*t*t+b*1000n*t+c*1000000n>0n);
    }
    const residual=reward-2n*P*d*N;
    check(N>0n&&residual>0n,'negative excess');
    const den=2n*Q*d*N;
    if(n===16) check(residual*10n**8n>7n*den);
    else check(residual*10n**4n>4n*den);
    return {name,residual,den};
  }
  const result = [
    flat(),
    lower("flat-table.json",[1n],32458456n,6250000n),
    lower("two-level-table.json",[3n,1n],3256n,625n)
  ];
  log(JSON.stringify(result,(k,v)=>typeof v==="bigint"?v.toString():v));
}
run(read, console.log);
