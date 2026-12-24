"""Exact equations for a pure code with common parity on five qubits."""
from array import array
from collections import Counter
from functools import cache,reduce
from itertools import combinations, combinations_with_replacement as cr, product
from math import factorial, gcd, prod
from operator import xor
from pathlib import Path
import sys
if __name__=="__main__":sys.path.insert(0,str(Path(__file__).resolve().parent))
import axisfour as ax
import degree8 as four
from axisfour import G,check

BASIS=four.local_basis()
PAIRS=list(cr(range(14),2))
PID={x:i for i,x in enumerate(PAIRS)}
ID=(0,1,2,3)
SW=(0,1,3,2)
HEIGHT=[1,3,6,6]
SUP=[{*four.LETTERS[a],*four.LETTERS[b]} for a,b in PAIRS]
UCH=[sum(3 in four.LETTERS[i] for i in z) for z in PAIRS]

@cache
def action(g,transpose):
    inv=tuple(g.index(i) for i in ID)
    out=[]
    for t in four.LETTERS:
        v,r=four.relabel(t,inv)
        out.append((four.LETTERS.index(v),r*(-1)**(transpose*len(t))))
    return tuple((PID[tuple(sorted((out[a][0],out[b][0])))],out[a][1]*out[b][1]) for a,b in PAIRS)

def variables():
    acts=[(ax.mapping(g,g,t),action(g,t)) for g in G for t in (0,1)]
    words=[];index={};reps=[]
    for v in cr(ax.LETTERS,4):
        j=reduce(xor,v)
        if j<v[-1] or j not in ax.UNITS:continue
        w=bytes(v+(j,))
        words.append(w)
        if (w,0) in index:continue
        maps=[(bytes(sorted(w.translate(m))),f) for m,f in acts]
        for h,(a,b) in enumerate(PAIRS):
            if (w,h) in index:continue
            orbit=set((x,f[h][0],f[h][1]) for x,f in maps)
            check((w,h)==min((x,t) for x,t,q in orbit),'orbit order')
            live=(w,h,-1) not in orbit
            if live:
                mult=32*factorial(5)//prod(factorial(r) for r in Counter(w).values())
                count=mult*len(orbit)*(1+(a!=b))
                n=256*count*prod(HEIGHT[max(0,len(four.LETTERS[t])-1)] for t in (a,b))
                tr=256*count if h==0 and all(x%17==0 for x in w) else 0
                reps.append((w,h,n,tr))
            num=len(reps) if live else 0
            for x,t,q in orbit:index[x,t]=num*q
    check(len(index)==len(words)*105,'missing orbit entry')
    return index,reps,words

@cache
def right(g):
    A=four.coeff(BASIS,four.perm(g))
    rows=[]
    for row in A:
        check(all((8*x).denominator==1 for x in row),'permutation denominator')
        rows.append([(i,int(8*v)) for i,v in enumerate(row) if v])
    def pair(a,b):
        k=Counter()
        for (i,u),(j,v) in product(rows[a],rows[b]):
            k[PID[min(i,j),max(i,j)]]+=u*v
        return [(i,v) for i,v in k.items() if v]
    return [pair(a,b) for a,b in PAIRS]

def low():
    keep,change=[],[]
    for a,b in product(range(4),range(8)):
        d=a.bit_count()-b.bit_count()
        if not d:keep.append(16*a+b)
        elif abs(d)==1:change.append((16*a+b,128 if d<0 else 8))
    for size in (0,2):
        n=5-size
        masks=[0]
        if not size:
            masks += [1<<i for i in range(5)]
            masks += [(1<<i)|(1<<j) for i,j in combinations(range(5),2)]
        for u,v in product(cr(keep,n),cr(change,size)):
            if reduce(xor,u+tuple(x for x,h in v)):continue
            tail=tuple(x+h for x,h in v)
            odd=sum(h==128 for x,h in v)%2
            entries=[]
            for a in range(1<<n):
                if a.bit_count()%2!=odd:continue
                w=tuple(x+136*((a>>j)&1) for j,x in enumerate(u))+tail
                entries.append((a,bytes(sorted(map(ax.axis,w)))))
            for mask in masks:
                h=Counter()
                for a,w in entries:h[w]+=(-1)**((a&mask).bit_count())
                row=ax.primitive(h)
                if row:yield size+mask.bit_count(),row

def equations(index,reps,words,parts=('kl','alt','row','pure')):
    rules={g:ax.mapping(ID,g) for g in G}
    def push(c,w,b,t):
        v=index[w,b]
        if v>0:c[v-1]+=t
        if v<0:c[-v-1]-=t
    seen=set()
    def new(c):
        p=ax.primitive(c)
        if not p:return None
        packed=array('i',(x for pair in p for x in pair)).tobytes()
        if packed not in seen:
            seen.add(packed)
            return p
    dic={}
    for k,row in low():dic.setdefault(row,set()).add(k)
    if 'kl' in parts:
        for row in sorted(dic):
            v=[(w,bytes(sorted(w.translate(rules[SW]))),t) for w,t in row]
            for a,u in enumerate(UCH):
                if min(dic[row])+u>2:continue
                c=Counter()
                for w,p,t in v:
                    push(c,w,a,-64*t)
                    for b,g in right(SW)[a]:push(c,p,b,3*t*g)
                if p:=new(c):yield 'kl',p
    if 'alt' in parts:
        for w,a,_,_ in reps:
            c=Counter()
            for g in G:
                v=bytes(sorted(w.translate(rules[g])))
                for b,u in right(g)[a]:push(c,v,b,u*ax.sign(g))
            if p:=new(c):yield 'alt',p
    if 'row' in parts:
        scale=[prod(-3 if u in h else 1 for u in [2,3]) for h in SUP]
        for w in words:
            if any(x&204 for x in w):continue
            for a,m in enumerate(scale):
                c=Counter()
                push(c,w,a,64*m)
                for b,g in right(SW)[a]:push(c,w,b,-g*scale[b])
                if p:=new(c):yield 'row',p
    if 'pure' in parts:
        for row in sorted(dic):
            for a,u in enumerate(UCH):
                if not any(0<k+u<=2 for k in dic[row]):continue
                c=Counter()
                for w,t in row:push(c,w,a,t)
                if p:=new(c):yield 'pure',p


DIM=(1,3,2)
OFF=(0,1,10)
@cache
def witness(k,g):
    M=four.change(BASIS,k,g)
    check(len(M)==14 and all(len(r)==14 and all(type(x)is int for x in r)for r in M),'local change')
    return M

def block(k,shape,t,directions,out):
    n=sum(sum(u) for u in shape)
    check(len(shape)==3 and list(map(len,shape))==[4,3,3] and 0<=n<=5 and
          all(all(type(x) is int and x>=0 for x in q) and
              all(h>=j for h,j in zip(q,q[1:])) for q in shape),'diagram')
    a,b=t
    check(type(a)is type(b)is int and 0<=a<=b<3,'spectator type')
    basis=list(ax.selected(shape,k))
    d,e=DIM[a],DIM[b]
    check(basis and directions and all(len(z)==len(basis)*d*e and
          all(type(x)is int for x in z) for z in directions),'integer vector')
    cols=list(zip(*directions))
    offset=(5-n)*ax.letter(k,0,0)
    # Contract across all vectors with this shape and this spectator basis.
    positions=[(i,j,14*(OFF[a]+(i//e)*d+j//e)+OFF[b]+(i%e)*e+j%e)
               for i,j in product(range(d*e),repeat=2)]
    for i,s in enumerate(basis):
        for j in range(i+1):
            L=[ax.entry(k,h,x,y) for h,x,y in zip((0,1,-1),s,basis[j])]
            L.sort(key=len)
            P=ax.times(ax.times(L[0],L[1]),L[2])
            # The combined logical test is symmetric. For i>j the reversed
            # contribution equals this one after exchanging spectator indices.
            terms=[(out[x+offset],v*(1+(i!=j))) for x,v in P.items() if x+offset in out]
            if not terms:continue
            for h,l,r in positions:
                v=sum(u*w for u,w in zip(cols[i*d*e+h],cols[j*d*e+l]))
                if v:
                    for row,z in terms:row[r]+=v*z

def one_form(index,reps,words,info,i):
    k,g=info['forms'][i]
    keys=[sum(ax.UNITS[v] for v in w) for w in words]
    out={h:[0]*196 for h in keys}
    blocks=vectors=0
    for lab,l,t,v in info['tests']:
        if lab==i:
            block(k,tuple(map(tuple,l)),t,v,out)
            blocks+=1
            vectors+=len(v)
    ax.entry.cache_clear()
    bound=max(max(map(abs,r)) for r in out.values())
    maps=[(ax.mapping(ID,h),a,witness(k,tuple(h))) for h,a in g]
    peak=max(abs(x) for _,_,S in maps for row in S for x in row)
    # Evaluate S^T A S by packing one signed index. Each entry has modulus
    # at most 196*bound*peak^2, so balanced extraction is unique.
    width=(196*bound*peak**2).bit_length()+2
    base=1<<width;mask=base-1;half=base>>1
    pack=[]
    for perm,c,S in maps:
        left=[sum(x<<(width*j) for j,x in enumerate(row)) for row in S]
        right=[[(j,x) for j,x in enumerate(col) if x] for col in zip(*S)]
        pack.append((perm,c,left,right))
    total=[0]*len(reps)
    for w,h in zip(words,keys):
        z=out[h]
        if not any(z):continue
        used=[(j%14,j//14,x) for j,x in enumerate(z) if x]
        for perm,c,left,right in pack:
            v=bytes(sorted(w.translate(perm)))
            rows=[0]*14
            for j,t,x in used:rows[j]+=x*left[t]
            for b,rr in enumerate(right):
                m=sum(x*rows[j] for j,x in rr)
                if not m:continue
                for a in range(14):
                    r=((m+half)&mask)-half
                    m=(m-r)>>width
                    if r:
                        t=index[v,PID[min(a,b),max(a,b)]]
                        if t:total[abs(t)-1]+=c*(r if t>0 else -r)
                check(m==0,'packed product')
    print('Form',i,blocks,'blocks',vectors,'vectors',flush=True)
    return total

def positives(index,reps,words,info):
    forms=info['forms']
    check(len(forms)==6 and all(type(k)is int and 0<=k<=2 and
          all(sorted(g)==list(ID) and all(type(x)is int for x in g) and
              type(a)is int for g,a in q) for k,q in forms),'logical input')
    check(all(type(i)is int and 0<=i<len(forms) for i,l,t,V in info['tests']),'test')
    ranks=[ax.logical(k,g) for k,g in forms]
    print('Logical ranks',ranks,flush=True)
    total=[0]*len(reps)
    for i in range(len(forms)):
        h=one_form(index,reps,words,info,i)
        total=[x+y for x,y in zip(total,h,strict=True)]
    return total

def verify(info,record=None):
    index,reps,words=variables()
    print('Orbits',len(reps),'words',len(words),flush=True)
    L=info['negative']
    check(type(L)is int and L>0,'positive margin')
    y=[L*t for w,h,n,t in reps]
    count=Counter()
    for (kind,row),a in zip(equations(index,reps,words),info['coeff'],strict=True):
        check(type(a)is int,'multiplier')
        count[kind]+=1
        for i,c in row:y[i]+=a*c
    print('Equations',dict(count),flush=True)
    check(count=={'kl':21293,'alt':21327,'row':385,'pure':7474},'equation counts')
    W=positives(index,reps,words,info)
    D=256*36*32*120*48*2
    R=0
    for x,z,(_,_,n,t) in zip(y,W,reps,strict=True):
        check(n>0 and D%n==0,'coefficient mass')
        R+=(x+z)**2*(D//n)
        if record is not None:record(x+z,n)
    check(R==info['squared'] and R<3456*D*L**2,'insufficient margin')
    print('Squared numerator',R,'denominator',D,'margin',L,flush=True)
    return R

def load(folder=None):
    import gzip, json, hashlib
    folder=Path(__file__).resolve().parent if folder is None else Path(folder)
    files=[folder/n for n in ('five.json','five.json.gz') if (folder/n).is_file()]
    check(len(files)==1,'expected exactly one parity certificate')
    src=files[0]
    b=src.read_bytes()
    print(src.name,'file SHA-256',hashlib.sha256(b).hexdigest(),flush=True)
    raw=gzip.decompress(b) if src.suffix=='.gz' else b
    print('Parity JSON SHA-256',hashlib.sha256(raw).hexdigest(),flush=True)
    return json.loads(raw)

if __name__=='__main__':
    verify(load())
