"""Independent integer replay by enumerating component words in the test vectors."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement
from pathlib import Path
from time import monotonic
import hashlib,json,sys

def check(ok):
    if not ok:raise ValueError("inconsistent certificate")

def local_label(x,y):
    return tuple(0 if i==0 else 2 if i==3 else 1 for i in (x,y,x^y))

L=sorted({local_label(x,y) for x in range(4) for y in range(4)})
tag={(x,y):L.index(local_label(x,y)) for x in range(4) for y in range(4)}
pair=[min((x,y) for x,y in tag if tag[x,y]==i) for i in range(10)]
table=[tuple(L.index(tuple(s[i] for i in p)) for s in L) for p in permutations(range(3))]
digits=tuple(1<<(4*i) for i in range(10))

@lru_cache(None)
def canonical(code):
    w=tuple(i for i in range(10) for _ in range((code>>(4*i))&15))
    check(len(w)==7)
    if sum(0 not in L[i] for i in w)%2:return None
    return min(bytes(sorted(p[i] for i in w)) for p in table)

# Only 0, +/-1 and +/-i occur in the small Pauli and permutation matrices.
A=(((1,0),(0,1)),((0,1),(1,0)),((0,-1j),(1j,0)),((1,0),(0,-1)))
def kron(P,Q):
    return tuple(tuple(x*y for x in r for y in s) for r in P for s in Q)
def mul(P,Q):
    return tuple(tuple(sum(a*b for a,b in zip(u,v)) for v in zip(*Q)) for u in P)
def tr(P):
    return sum(P[i][i] for i in range(len(P)))
def small(scalar):
    check(scalar.imag==0 and int(scalar.real)==scalar.real)
    return int(scalar.real)

def local_rows(name):
    # Unscaled, real Pauli matrices for each of the ten possible labels.
    H=[[[0]*8 for _ in range(8)] for _ in range(10)]
    for i,j in tag:
        a,b,c=A[i],A[j],A[i^j]
        z=tr(mul(mul(a,b),c)).conjugate()/2
        T=kron(kron(a,b),c)
        for u in range(8):
            for v in range(8):
                H[tag[i,j]][u][v]+=small(z*T[u][v])
    bits=list(product(range(2),repeat=3))
    def change(g):
        P=[[int(tuple(y[i] for i in g)==x) for y in bits] for x in bits]
        J=kron(A[2],kron(A[0],A[0]))
        F=[]
        for h in H:
            Q=mul(h,P)
            if name!='a':
                M=[[Q[4*(j//4)+i%4][4*(i//4)+j%4] for j in range(8)] for i in range(8)]
                Q=mul(mul(J,M),J)
            F.append([small(Q[0][0])]+[small(Q[i][j]) for i in (1,2,4) for j in (1,2,4)])
        return [[(digits[h],v) for h,v in enumerate(y) if v] for y in zip(*F)]
    # Form c uses the two orders of the product of two swaps.
    p,s,t=(0,1,2),(1,0,2),(2,1,0)
    if name=='a':return [(1,change(p))]
    if name=='b':return [(1,change(s))]
    check(name=='c')
    return [(8,change(p)),(-3,change(s)),(-3,change(t)),
            (1,change(tuple(s[j]for j in t))),(1,change(tuple(t[j]for j in s)))]

def detsign(x):
    return 1-2*(sum(q>r for h,q in enumerate(x) for r in x[h+1:])%2)

def basis(l):
    a,b,c=l[0]-l[1],l[1]-l[2],l[2]
    check(a>=0 and b>=0 and c>=0 and sum(l)<=7)
    words=lambda n:combinations_with_replacement(range(3),n)
    D=[(tuple(p),detsign(p)) for p in permutations(range(3))]
    out=[]
    for x,y in product(words(a),words(b)):
        r=[]
        for u,v in product(set(permutations(x)),set(permutations(y))):
            for h,p in product(product((0,1),repeat=b),product(D,repeat=c)):
                z=u+tuple((i+1+(e^j))%3 for i,e in zip(v,h) for j in [0,1])+sum((k for k,_ in p),())
                s=(-1)**sum(h)
                for k,sign in p:s*=sign
                r.append((z,s))
        out.append(r)
    return out

def matrix_poly(groups):
    # Expand the outer products of the actual vectors. The first local symbol
    # is |000><000|. The others are in row-major order in the weight-one slice.
    out=defaultdict(int)
    for l,tests in groups.items():
        E=basis(l)
        check(all(len(y)==len(E) for y,_ in tests))
        offset=7-sum(l)
        for u,r in enumerate(E):
            for v,s in enumerate(E):
                b=sum(y[u]*y[v]*t for y,t in tests)
                if b:
                    h=Counter()
                    for p,i in r:
                        for q,j in s:
                            code=offset
                            for k,m in zip(p,q):code+=digits[1+3*k+m]
                            h[code]+=i*j
                    for k,z in h.items():out[k]+=z*b
    return {a:x for a,x in out.items() if x}

def substitute(f,coeff):
    # Multivariate Horner evaluation with the largest symbol eliminated first.
    a={k:{0:v} for k,v in f.items()}
    for _ in range(7):
        b={}
        for w,z in a.items():
            i=(w.bit_length()-1)//4
            y=b.setdefault(w-digits[i],defaultdict(int))
            for j,c in coeff[i]:
                for p,x in z.items():y[p+j]+=c*x
        a=b
    check(list(a)==[0])
    return a[0]

@lru_cache(None)
def partial(w):
    x,y=zip(*(pair[i] for i in w))
    out=Counter()
    for p in product(range(4),repeat=len(w)):
        h=sum(digits[tag[t,t^a^b]] for t,a,b in zip(p,x,y))
        z=sum(t!=a and t!=0 and a!=0 for t,a in zip(p,x))
        out[h]+=(-1)**z
    return [(u,v)for u,v in out.items() if v]

def run(data,sign,record=None,cycle_factor=1):
    start=monotonic()
    def log(*a):print(round(monotonic()-start,3),*a,flush=True)
    total=Counter()
    def add(w,x):total[canonical(w)]+=x
    scale=data['scale']
    check(type(scale)is int and scale>0)
    check(type(sign)is int and sign in (0,1,-1,-2) and data.get('sign',0)==sign)
    u,v=(7,6) if sign==0 else (264,90)
    # Sum directly over the 21 axes at weight one and the 21 pairs.
    if sign==-2:u,v=1410,456
    for i in range(7):
        for a in (1,2,3):
            add(6+digits[tag[a,a]],u*scale)
            if sign==-2 and a==3:add(6+digits[tag[a,a]],-600*scale)
        for j in range(i):add(5+2*digits[tag[3,3]],v*scale)
    if sign:
        if sign==-2:
            for i,j in permutations(range(7),2):
                a=[3 if p==i else 0 for p in range(7)]
                b=[3 if p==j else 0 for p in range(7)]
                add(sum(digits[tag[x]] for x in zip(a,b)),-810*scale)
        for i,j,k in permutations(range(7),3):
            w=[(0,0)]*7
            w[i]=(3,0)
            w[j]=(3,3)
            w[k]=(0,3)
            add(sum(digits[tag[h]]for h in w),(-300 if sign==-2 else 60*sign)*scale)
    for name,c in data['equations']:
        w=tuple(map(int,name))
        check(len(w)==7 and all(i in range(10) for i in w))
        check(type(c)is int and sum(pair[i][0]!=0 for i in w)<=2)
        add(sum(digits[i] for i in w),-128*c)
        for (p,x),(q,y) in product(partial(w[:3]),partial(w[3:])):add(p+q,3*c*x*y)
    log("equations",len(data['equations']))
    sets={lab:defaultdict(list)for lab in 'abc'}
    for (t,*l),v,m in data['tests']:
        check(type(m)is int and m>0 and all(type(x)is int for x in v))
        if t=='d':
            w=list(map(int,l[0]))
            check(v==[1] and any(all(L[i][j]==0 for i in w)for j in range(3)))
            add(sum(digits[i]for i in w),m)
        else:sets[t][tuple(l)].append((v,m))
    for lab,H in sets.items():
        f=matrix_poly(H)
        log("expanded",lab,len(H),len(f))
        for i,(r,coeff) in enumerate(local_rows(lab)):
            if lab=='c' and i>=3:r*=cycle_factor
            for k,v in substitute(f,coeff).items():add(k,r*v)
    total.pop(None,None)
    if record is not None:record(total)
    x=total.pop(bytes(7))
    y=sum(map(abs,total.values()))
    log("integer sum",x,y)
    check(x==data['constant'] and y==data['radius'])
    factor,goal={0:(3,10),-1:(5,426),1:(5,384),-2:(100,42837)}[sign]
    check(factor*(x+y)<goal*scale)
    log("verified",len(total)+1,goal*scale-factor*(x+y))

if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]/'checks'
    for label,sgn in [('axes',0),('minus',-1),('plus',1),('mixed',-2)]:
        b=(root/(label+'.json')).read_bytes()
        print(hashlib.sha256(b).hexdigest(),flush=True)
        run(json.loads(b),sgn)
