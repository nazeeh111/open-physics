// Independent reconstruction in Z[s]. The characteristic coefficients, rather
// than pivots, determine the inertia of every symmetric multiplier.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';
const zero = [0n,0n,0n], one = [1n,0n,0n], s = [0n,1n,0n];
const plus = (a,b) => a.map((x,i) => x+b[i]);
const scale = (a,m) => a.map(x => x*BigInt(m));
const negative = a => scale(a,-1);
const nonzero = a => a.some(v => v !== 0n);
function times(a,b) {
  const z = [0n,0n,0n,0n,0n];
  for (let i=0;i<3;i++) for (let j=0;j<3;j++) z[i+j] += a[i]*b[j];
  for (let k=4;k>=3;k--) {
    z[k-1] += 2n*z[k]; z[k-2] += 17n*z[k]; z[k-3] -= 2n*z[k];
  }
  return z.slice(0,3);
}
const t = [17n,2n,-1n];
assert(!nonzero(plus(times(s,t),[-2n,0n,0n])));
const den = 1n << 768n;
const poly = x => ((x-2n*den)*x-17n*den**2n)*x+2n*den**3n;
let lo=5n*den, hi=6n*den;
while (hi-lo>1n) {
  const mid=(lo+hi)>>1n;
  if (poly(mid)>0n) hi=mid;
  else lo=mid;
}
assert(poly(lo)<0n && poly(hi)>0n);
function positive([x,y,z]) {
  return x*den**2n + y*(y<0n ? hi : lo)*den + z*(z<0n ? hi : lo)**2n > 0n;
}

// For real symmetric M, det(I+zM) has nonnegative coefficients exactly
// when M is positive semidefinite. A negative eigenvalue gives a positive root.
function inertia(M) {
  const n=M.length;
  let X=M.map((row,i)=>row.map((_,j)=>i===j ? one : zero));
  const sparse=M.map(row=>row.flatMap((v,j)=>nonzero(v)?[[j,v]]:[]));
  let rank=0;
  for (let r=1;r<=n;r++) {
    const Y=M.map((row,i)=>row.map((_,j)=>{
      let v=zero;
      for (const [k,b] of sparse[i]) if (nonzero(X[k][j])) v=plus(v,times(b,X[k][j]));
      return v;
    }));
    const e=Y.reduce((v,row,i)=>plus(v,row[i]),zero).map(x=>{
      assert.equal(x%BigInt(r),0n); return x/BigInt(r);
    });
    if (nonzero(e)) { assert(positive(e)); assert.equal(r,++rank); }
    X=Y.map((row,i)=>row.map((a,j)=>plus(i===j ? e : zero,negative(a))));
  }
  for (const row of X) for (const a of row) assert(!nonzero(a));
  return rank;
}

const natural = (a,b)=>b ? natural(b,a%b) : a;
const path=process.argv[2] || new URL('./multipliers.txt',import.meta.url);
const lines=readFileSync(path,'utf8').trim().split(/\r?\n/).map(line=>line.split(/\s+/).map(BigInt));
assert.equal(lines.length,19);
const L=lines.reduce((a,[d])=>{assert(d>0n);return a/natural(a,d)*d;},2000n);
function decode([d,...r]) {
  assert.equal(r.length%3,0);
  const values=[];
  for (let i=0;i<r.length;i+=3) values.push(
    plus([r[i],0n,0n],times(t,plus([r[i+1],0n,0n],scale(t,r[i+2])))));
  return [d,values];
}
const sum1=plus(one,s);
const ranks=[];
const matrices=lines.slice(0,-1).map(line=>{
  const [d,r]=decode(line);
  const n=(Math.sqrt(1+8*r.length)-1)/2;
  assert(Number.isInteger(n));
  const M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>{
    const a=Math.max(i,j);
    return r[a*(a+1)/2+Math.min(i,j)];
  }));
  ranks.push(inertia(M));
  return M.map(row=>row.map(v=>scale(times(sum1,v),L/d)));
});
const [eqDen,eqRaw]=decode(lines.at(-1));
const equalities=eqRaw.map(v=>scale(times(sum1,v),L/eqDen));
assert.equal(equalities.length,112);

// Apply a linear identity to a list of formal entries, after multiplying
// by 4L(s+1). Only small integer weights appear in these lists.
const group=[0,1,2,3], bit=[0,1], names=new Map();
const moves=[];
for (const a of [1,2,3]) for (const b of [1,2,3]) if (a!==b) moves.push([0,a,b,a^b]);
const x=l=>l>>1, y=l=>l&1, swap=l=>2*y(l)+x(l);
const test=(i,j)=>i && j && i!==j ? -1 : 1;
const nz=i=>Number(i!==0);
const ranges=f=>f ? group : [0], flags=f=>f ? bit : [0];
const pair=(a,b)=>[a,b].sort().join('/');
const single=k=>[[k,1]];
const scaled=(k,list)=>list.map(([i,w])=>[i,w*k]);
const first=arr=>arr.sort()[0];
const plusTerm=(arr,entry,k=1)=>arr.push(...scaled(k,entry));
function apply(weight,list,factor=4) {
  for (const [key,w] of list) {
    assert(Number.isInteger(w*factor));
    names.set(key, plus(names.get(key)||zero,scale(weight,w*factor)));
  }
}
let block=0,eq=0;
function gram(rows,fn) {
  const M=matrices[block++];
  assert.equal(M.length,rows.length);
  for (let i=0;i<rows.length;i++) for (let j=0;j<=i;j++)
    apply(M[i][j],fn(rows[i],rows[j]),i===j?4:8);
}
const linear=terms=>apply(equalities[eq++],terms);
function raw(kind,l,r,a,h,p,b) {
  if ((r && !x(l)) || (a && !y(l)) || (p && !x(h)) || (b && !y(h))) return [];
  const choices=[];
  for (const f of moves) {
    choices.push(pair(''+l+f[r]+f[a],''+h+f[p]+f[b]));
    choices.push(pair(''+swap(l)+f[a]+f[r],''+swap(h)+f[b]+f[p]));
  }
  return single(kind+first(choices));
}
const mu=(l,a,b)=>a>x(l)||b>y(l)?[]:single('mu'+pair(2*x(l)+a,2*y(l)+b));
const K=(a,b)=>single('K'+pair(a,b));
const mass=address=>group.flatMap(l=>mu(l,x(address),y(address)));
function W(i,j,p,q) {
  const flip=([f,h,k])=>[1-f,h,k];
  return single('W'+first([''+i+j+pair(p,q),''+j+i+pair(flip(q),flip(p))]));
}
function C(v,A,B) {
  const key=first(moves.map(f=>{
    const label=([_,l,r,a])=>''+l+f[r]+a;
    return ''+f[v]+pair(label(A),label(B));
  }));
  return single('C'+key);
}

const off=[0,1,2,3];
const orbits=[[[0,0]],[],[],[],[]];
for (const a of [1,2,3]) {
  orbits[1].push([a,0]); orbits[2].push([0,a]); orbits[3].push([a,a]);
  for (const b of [1,2,3]) if (a!==b) orbits[4].push([a,b]);
}
const contrast=a=>a===1?2:-1;
const combos=[
  orbits.map(O=>O.map(([a,b])=>[a,b,1])),
  [1,2,3,4,4].map((n,k)=>orbits[n].map(([a,b])=>[a,b,contrast(k===3?b:a||b)])),
  [orbits[4].map(([a,b])=>[a,b,((b-a+3)%3===1)?1:-1])]
];
for (const sign of [-1,1]) for (const basis of combos) {
  const rows=[];
  for (const l of group) for (const terms of basis)
    if (terms.every(([a,b])=>nz(a)<=x(l) && nz(b)<=y(l))) rows.push([l,terms]);
  gram(rows,([l,A],[h,B])=>{
    const out=[];
    for (const [r,a,u] of A) for (const [p,b,w] of B) {
      plusTerm(out,raw('D',l,r,a,h,p,b),u*w);
      plusTerm(out,raw('B',l,r,a,h,p,b),u*w*sign);
    }
    return out;
  });
}
for (const l of group) for (const h of group.slice(l)) {
  if (l===h && x(l)) for (const b of flags(y(l)))
    gram([b],()=>[...scaled(1/4,mu(l,1,b)),...scaled(-3/4,mu(l,0,b))]);
  for (const d of group) {
    const sum=[];
    for (const r of off) for (const a of off) if (2*nz(r)+nz(a)===d)
      plusTerm(sum,raw('D',l,r,a,h,r,a));
    if (sum.length) linear(l===h ? [...sum,...scaled(-1,mu(l,x(d),y(d)))] : sum);
  }
  for (const [r,b] of [[0,1],[1,1],[1,2]]) {
    const sum=off.flatMap(a=>raw('D',l,a,r,h,a^b,r));
    if (sum.length) linear(sum);
  }
}
for (const [name,kind,A,B] of [['v','D',2,2],['w','D',2,1],['u','D',1,1],['VV','B',2,2],['TT','B',1,1]]) {
  const sum=single(name);
  for (const l of group) for (const h of group)
    for (const [r,a] of orbits[A]) for (const [p,b] of orbits[B])
      plusTerm(sum,raw(kind,l,r,a,h,p,b),-1);
  linear(sum);
}
const labels=[0,2,3];
const triangular=(set,job)=>set.forEach((a,i)=>set.slice(i).forEach(b=>job(a,b)));
for (const i of bit) {
  for (const j of flags(i)) {
    const rows=bit.flatMap(side=>labels.flatMap(k=>flags(side?i:j).map(h=>[side,k,h])));
    gram(rows,(a,b)=>W(i,j,a,b));
  }
  const left=(j,a,b,t)=>W(i,j,[0,a,t],[0,b,t]);
  triangular(labels,(a,b)=>{
    const out=bit.flatMap(j=>left(j,a,b,0));
    if (a===b) for (const r of bit) plusTerm(out,mu(2*i+x(a),r,y(a)),-1);
    linear(out);
  });
  gram(labels,(a,b)=>[...scaled(1/4,left(1,a,b,0)),...scaled(-1,left(1,a,b,1))]);
}
const gates=(unit,a)=>!unit?[[0,1]]:a?[[0,1],[1,-1]]:[[1,1]];
for (const a of group) for (const b of group) {
  const sum=K(a,b);
  for (const l of group) for (const h of group) {
    if ((l&a)!==a || (h&b)!==b) continue;
    const slice=[];
    for (const r of off) for (const u of off) {
      if (a!==2*nz(r)+nz(u)) continue;
      for (const p of off) for (const v of off) {
        if (b!==2*nz(p)+nz(v)) continue;
        plusTerm(slice,raw('B',l,r,u,h,p,v),-test(r,p)*test(u,v)/2);
      }
    }
    sum.push(...slice);
    if (4*l+a<=4*h+b) {
      for (const [i,r] of gates(x(l),x(a))) for (const [j,p] of gates(x(h),x(b)))
        plusTerm(slice,W(x(l),x(h),[0,2*y(l)+y(a),j],[1,2*y(h)+y(b),i]),r*p);
      linear(slice);
    }
  }
  if (a<=b) linear(sum);
}

function lifted(v,a,b,keep) {
  const terms=[];
  if (a[0]+b[0]===0) {
    if (keep) return C(v,a,b);
    plusTerm(terms,C(v,a,b),-1);
  }
  function expand([kind,l,r,z]) {
    if (kind) return [[l,r,v,1]];
    return off.filter(u=>nz(u)===z).map(u=>[l,r,u,test(u,v)]);
  }
  for (const [l,r,u,g] of expand(a)) for (const [h,p,w,d] of expand(b))
    plusTerm(terms,raw(a[0]===b[0]?'D':'B',l,r,u,h,p,w),g*d);
  return terms;
}
for (const v of bit) for (const keep of bit) {
  const left=group.flatMap(l=>ranges(x(l)).flatMap(r=>flags(y(l)).map(a=>[0,l,r,a])));
  const right=group.filter(l=>x(l)!==keep && y(l)>=v)
    .flatMap(l=>ranges(x(l)).map(r=>[1,l,r,0]));
  gram([...left,...right],(a,b)=>lifted(v,a,b,keep));
}
for (const i of bit) triangular(labels,(a,b)=>{
  const terms=scaled(-1,W(i,0,[0,a,0],[0,b,0]));
  for (const v of group) for (const r of ranges(i)) {
    const X=k=>[0,2*i+x(k),r,y(k)];
    plusTerm(terms,C(v,X(a),X(b)),1/4);
  }
  linear(terms);
});
assert.equal(block,18);
assert.equal(eq,112);

// Subtract 4L(s+1) times the proposed bound, where 2d = s^2-s-18.
const D=[-18n,-1n,1n];
for (const a of group) {
  apply(scale(times(sum1,s),-2n*L),mass(a));
  for (const b of group) apply(scale(sum1,4n*L),K(a,b));
  if (a!==3) {
    apply(scale(times(D,sum1),a===0?L:L/2n),mass(a));
    apply(scale(sum1,L/1000n),mass(a));
  }
}
for (const a of bit) for (const b of bit) apply(scale(times(D,sum1),2n*L),K(a,2*b));
for (const [k,w] of [['v',-1],['u',-1],['w',2],['VV',1],['TT',1]])
  apply(scale(D,BigInt(w)*L/2n),single(k));
apply(scale(D,-2n*L),K(1,2));
apply(scale(sum1,-L/500n),K(0,0));
const bad=Array.from(names).filter(([_,r])=>nonzero(r));
assert.equal(bad.length,0,'residuals '+bad.length+' at '+bad.slice(0,3).map(([k])=>k).join(', '));
console.log('orders',...matrices.map(M=>M.length));
console.log('ranks',...ranks);
console.log(names.size,'coefficient identities and',eq,'equality terms in Z[s] verified');
