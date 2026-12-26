// Independent check using explicit orbit enumeration, row translations,
// an integer square root test and the two-projection inverse.
import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
const need = (cond,s)=>{if (!cond) throw Error(s)}
// Nothing in the input needs rounding through an IEEE double.
const source = readFileSync(process.argv.slice(2).find(a=>a!=='--translations') ?? fileURLToPath(new URL('./bell3.json',import.meta.url)), 'utf8')
need(/^[\s\[\]\-\d,:{}"a-z]+$/.test(source),'format')
const data = JSON.parse(source.replace(/-?\d+/g, v=>'"'+v+'"'))
const den=BigInt(data.den),sc=BigInt(data.square),N=data.values.length
need(den===10n**17n && sc===10n**14n && N===1355,'scales')
const coeffs=data.values.map(v=>BigInt(v[3]))
const rev=u=>u.slice().reverse()
const code=(x,y,b,u)=>u.reduce((p,c)=>p*64+c,(x*3+y)*16+b)
const elems=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
const orbit=new Map(),original=new Map()
function add(x,y,b,w,j) {
  let ix=code(x,y,b,w)
  if(orbit.has(ix))need(orbit.get(ix)===j,'classes intersect')
  orbit.set(ix,j)
}
for(let j=0;j<N;j++) {
  const [i,w0,b0]=data.values[j]
  const w=w0.map(Number),y=Number(i)
  original.set(code(1,y,Number(b0),w),j)
  for(const p of elems)for(const r of elems)for(const f of [0,1]){
    const tr=a=>{
      let h=a>>4,i=p[(a>>2)&3],k=r[a&3]
      return f ? [0,32,16][h]+4*k+i : 16*h+4*i+k
    }
    const a=1+f,c=f?3-y:y,v=w.map(tr)
    let ell=v.reduce((z,i)=>z^(i&15),0)
    for(let b of !v.length&&a===c?[0,1,2,3]:[0]) {
      let t=tr(Number(b0))^(b*(f?1:4))
      add(a,c,t,v,j);add(c,a,t^ell,rev(v),j)
    }
  }
}
function lookup(x,y,b,w){
  let t=orbit.get(code(x,y,b,w))
  need(t!==undefined,'index missing')
  return t
}
const all=h=>h===0?Array.from({length:15},(_,i)=>1+i):h===1?[20,24,28]:[33,34,35]
const join=(u,v)=>{
  let w=rev(u)
  for (let b of v) {
    if(w.length && (w.at(-1)>>4)===(b>>4)){
      let t=(b^w.pop())&15
      if(t)w.push(t+(b&48))
    } else w.push(b)
  }
  return w
}
function list(g){
  const z=[]
  for(let x=1;x<=2;x++){
    const base=[[]]
    for(let t=0;t<3;t++)if(t!==g&&t!==x)for(const a of all(t))base.push([a])
    for(const u of base) {
      z.push([x,u])
      if(u.length||x!==g)for(const a of all(g))z.push([x,[a,...u]])
    }
  }
  return z
}
function address(b,[x,u],[y,v]){
  for(let a of u)b^=a&15
  let w=join(u,v)
  if(w.length&&(w[0]>>4)===x)b^=w.shift()&15
  if(w.length&&(w.at(-1)>>4)===y)w.pop()
  return lookup(x,y,b,w)
}
const vec=()=>Array(N).fill(0n)
const dot=(v,w)=>v.reduce((s,c,i)=>s+c*w[i],0n)
const mad=v=>v<0n?-v:v
const sum=v=>v.reduce((a,b)=>a+b,0n)
function isqrt(v){
  need(v>0n,'nonpositive radicand')
  let p=1n<<BigInt(Math.ceil(v.toString(2).length/2))
  for(;;){
    let s=(p+v/p)/2n
    if(s>=p)return p
    p=s
  }
}
function gramTest(G) {
  const n=G.length,scale=10n**10n,M=scale*scale,cut=10n**6n
  const A=Array.from({length:n},()=>Array(n).fill(0n))
  for(let j=0;j<n;j++)for(let i=j;i<n;i++){
    let v=(G[i][j]-(i===j?cut:0n))*M
    for(let l=0;l<j;l++)v-=A[i][l]*A[j][l]
    A[i][j]=i===j?isqrt(v):v/A[j][j]
  }
  let margin=cut*M*2n
  for(let i=0;i<n;i++){
    let r=0n
    for(let j=0;j<n;j++){
      let v=G[i][j]*M-dot(A[i],A[j])
      r+=i===j?v:-mad(v)
    }
    if(r<margin)margin=r
    need(r>0n,'diagonal dominance')
  }
  return margin
}
// Test prefixing by generators on every group list. Check the translation
// identity directly, before using the three matrices in the certificate.
function translations() {
  const reps=[[],[],[]]
  let count=0
  for(const g of [0,1,2]){
    const rows=list(g)
    const label=(x,w)=>[x,...w].join()
    const ids=new Map(rows.map(([x,u],i)=>[label(x,u),i]))
    for(const a of (g===0?[1,2,4,8]:all(g).slice(0,2))){
      const perm=rows.map(([x,u])=>{
        let w=join([a],u)
        if(w.length && (w.at(-1)>>4)===x)w.pop()
        return ids.get(label(x,w))
      })
      need(perm.every((j,i)=>perm[j]===i),'translation')
      reps[g].push(perm)
      for(const prev of reps[g])need(prev.every((j,i)=>perm[j]===prev[perm[i]]),'commutation')
      for(let b=0;b<16;b++)for(let j=0;j<rows.length;j++)for(let k=0;k<=j;k++){
        const p=address(b,rows[j],rows[k])
        const r=address(b^(a&15),rows[perm[j]],rows[perm[k]])
        need(p===r,'translation invariance')
        count++
      }
    }
  }
  console.log('translation checks',count)
}
if(process.argv.includes('--translations'))translations()
const squares=vec(),lower=[],used=new Set()
for(let [i,[g,b]] of [[0,0],[1,0],[1,1]].entries()){
  const F=data.factors[i].map(u=>u.map(BigInt)),rows=list(g)
  need(rows.length===F.length && F.every(x=>x.length===[48,70,95][i]),'square size')
  let H=rows.map((r,k)=>rows.map((s,l)=>{
    let j=address(b,r,s)
    used.add(j)
    squares[j]+=dot(F[k],F[l])
    return coeffs[j]
  }))
  lower.push(gramTest(H))
}
need(used.size===N,'unused class')
const tr=vec(),total=vec(),P=vec(),B=vec(),C=vec()
for(let i=1;i<=2;i++)for(let j=1;j<=2;j++){
  for(let h=0;h<16;h++){
    const v=address(h,[i,[]],[j,[]])
    total[v]+=1n
    if(j===i)tr[v]+=1n
    if(!h)B[v]+=1n
    for(let l=0;l<16;l++){
      const u=address(h,[i,[]],[j,l?[l]:[]])
      P[u]++
      if(!h)C[u]++
    }
  }
}
need(dot(tr,coeffs)===den,'trace')
const price=BigInt(data.weights[0]),pay=tr.map(x=>x*price)
const cmp=(i,j)=>i-j
const allZero=new Set()
for(const [x,w0] of data.values) {
  const w=w0.map(Number)
  if(+x!==1 || !(w.reduce((s,v)=>s^v,0)&3))continue
  const ids=Array.from({length:16},(_,b)=>lookup(1,1,b,w)).sort(cmp)
  allZero.add(ids.join())
}
need(allZero.size===51,'distinct zero count')
const covered=new Set()
for(const [des,v] of data.weights.slice(1)){
  let ix=[]
  for(const [x,w,b,k] of des){
    const j=original.get(code(1,+x,+b,w.map(Number)))
    need(j!==undefined,'price index')
    for(let t=0;t<+k;t++)ix.push(j)
  }
  const [y,w]=data.values[ix[0]]
  need(+y===1&&(w.reduce((s,v)=>s^(+v),0)&3)!==0 && w.length<=3,'wrong grade')
  let test=Array.from({length:16},(_,b)=>lookup(1,1,b,w.map(Number))).sort(cmp).join()
  need(ix.sort(cmp).join()===test && allZero.has(test) && !covered.has(test),'zero form')
  covered.add(test)
  need(sum(ix.map(i=>coeffs[i]))===0n,'nonvanishing price')
  for(let i of ix)pay[i]+=BigInt(v)
}
need(covered.size===allZero.size,'zero count')
// q G = I + ((q-1)(P+B)+PB+BP)/((q-1)^2-1/16).
function score(q,m){
  const a=q-m,w=16n*a*a-m*m
  return [total.map((v,j)=>m*(w*v+a*m*(P[j]+16n*B[j])+2n*m*m*C[j])),q*w]
}
for(const [a,b,r] of [[4n*57631533n,100000000n,0n],[23n,10n,1n]]){
  const [u,v]=score(a,b)
  const excess=dot(u,coeffs)-den*v
  need(240n*excess>r*den*v,'lower comparison')
  console.log('lower',String(excess),String(den*v))
}
const [u,v]=score(4n*57631548n,100000000n)
const L=den*v*sc*sc
const gap=8n*(den-price)*v*sc*sc-sum(u.map((a,j)=>mad((den*a-v*pay[j])*sc*sc+den*v*squares[j])))
need(gap>0n,'dual test')
console.log('upper margin',String(gap),String(8n*L))
console.log('diagonal margins in units of 10^-20',lower.map(String))
console.log('verified degree-three comparison')
