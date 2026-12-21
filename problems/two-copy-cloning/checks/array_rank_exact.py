#!/usr/bin/env python3
"""Third check of product inputs for a four-setting comparison.

Adapted from an independent Codex review. No solver or other verification
program is required. Run python3 -IBu array_rank_exact.py with the JSON
file alongside. Reconstruct both identities over a finite rational algebra.
Bound the perturbations with integer endpoints. Check the shifted original
weights by all leading principal minors.

Exact rational algebra for t=2 alpha, w=2 sqrt(1-alpha^2). No third-party tools.

The defining relations are t^6+2t^5-6t^4-4t^3+8t^2-8=0, w^2=4-t^2.
Elements have degree at most 5 in t, 1 in w, and one integer denominator.
No irreducibility theorem is needed. Each inverse is checked by multiplication.
"""
from math import gcd, isqrt
import collections
import hashlib
import itertools
import json
import pathlib
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Run without -O or -OO')

def poly_mul(a,b):
    c=[0]*13
    z=[0]*11
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                if v:
                    if i<6 and j<6:
                        c[i+j]+=u*v
                    elif i>=6 and j>=6:
                        h=i+j-12
                        q=u*v
                        c[h]+=4*q
                        c[h+2]-=q
                    else:
                        z[i+j-6]+=u*v
    for row in c,z:
        for i in range(len(row)-1,5,-1):
            d=row[i]
            if d:
                row[i-1]-=2*d
                row[i-2]+=6*d
                row[i-3]+=4*d
                row[i-4]-=8*d
                row[i-6]+=8*d
    return tuple(c[:6]+z[:6])

class K:
    __slots__ = ('v','d')
    def __init__(self, value, denominator=1):
        if denominator==0:
            raise ArithmeticError('zero denominator')
        v = (value,) + (0,)*11 if isinstance(value,int) else tuple(value)
        assert len(v)==12 and all(type(x) is int for x in v)
        g = gcd(denominator, *v) if denominator != 1 else 1
        if denominator<0: g=-g
        self.v=v if g==1 else tuple(x//g for x in v)
        self.d=denominator//g
    def __bool__(self): return any(self.v)
    def __hash__(self): return hash((self.v,self.d))
    def __eq__(self,o):
        if isinstance(o,int): return self.d==1 and self.v[0]==o and not any(self.v[1:])
        return self.d==o.d and self.v==o.v
    def __repr__(self): return f'K({self.v}, {self.d})'
    def __neg__(self): return K((-x for x in self.v),self.d)
    def __add__(self,o):
        if isinstance(o,int):
            if not o: return self
            return K((self.v[0]+o*self.d,)+self.v[1:],self.d)
        if not o: return self
        if not self: return o
        if self.d==o.d: return K((x+y for x,y in zip(self.v,o.v)),self.d)
        h=gcd(self.d,o.d)
        m,n=self.d//h,o.d//h
        return K((x*n+y*m for x,y in zip(self.v,o.v)),self.d*n)
    __radd__=__add__
    def __sub__(self,o):
        if isinstance(o,int): return self+(-o)
        if not o: return self
        if not self: return -o
        if self.d==o.d: return K((x-y for x,y in zip(self.v,o.v)),self.d)
        h=gcd(self.d,o.d)
        m,n=self.d//h,o.d//h
        return K((x*n-y*m for x,y in zip(self.v,o.v)),self.d*n)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if isinstance(o,int):
            if o==0: return ZERO
            if o==1: return self
            return K((x*o for x in self.v),self.d)
        if not self or not o: return ZERO
        if not any(self.v[1:]):
            if self.v[0]==self.d: return o
            return K((x*self.v[0] for x in o.v),self.d*o.d)
        if not any(o.v[1:]): return o*self
        return K(poly_mul(self.v,o.v),self.d*o.d)
    __rmul__=__mul__
    def __truediv__(self,o):
        if isinstance(o,int): return K(self.v,self.d*o)
        return self*inverse(o)
    def __rtruediv__(self,o): return o*inverse(self)
    def __pow__(self,n):
        if n<0: return inverse(self)**(-n)
        if n==0: return ONE
        if n==1: return self
        h=self**(n//2)
        return h*h if n%2==0 else h*h*self
    def size(self): return max(self.d.bit_length(),*(abs(x).bit_length() for x in self.v))

ZERO=K(0); ONE=K(1)
UNITS=[tuple(int(i==j) for i in range(12)) for j in range(12)]
T=K(UNITS[1]); W=K(UNITS[6])
@lru_cache(None)
def inverse(x):
    if not any(x.v[1:]):
        return K(x.d,x.v[0])
    # Solve M_x * y = 1 over Q by fraction-free Gauss-Jordan.
    cols=[poly_mul(x.v,u) for u in UNITS]
    m=[list(r)+[x.d*(i==0)] for i,r in enumerate(zip(*cols))]
    prev=1
    for j in range(12):
        p=next(k for k in range(j,12) if m[k][j])
        m[p],m[j]=m[j],m[p]
        a=m[j][j]
        for i in range(12):
            if i==j: continue
            z=m[i][j]
            for h in range(j+1,13):
                q,r=divmod(a*m[i][h]-z*m[j][h],prev)
                if r: raise ArithmeticError('inexact Gauss-Jordan')
                m[i][h]=q
        prev=a
    y=K([r[-1] for r in m],prev)
    assert y*x==1
    return y

def qpoly(t,d):
    return t**6+2*t**5*d-6*t**4*d**2-4*t**3*d**3+8*t**2*d**4-8*d**6

def encloser(bits):
    """Bound each element using exact integer endpoints for t^i w^j."""
    D=1<<bits
    l,r=174*D//100,176*D//100
    assert qpoly(l,D)<0<qpoly(r,D)
    while r-l>1:
        h=(r+l)//2
        if qpoly(h,D)>0: r=h
        else: l=h
    assert qpoly(l,D)<=0<qpoly(r,D)
    u,v=isqrt(4*D*D-r*r),isqrt(4*D*D-l*l)+1
    lo=[l**i*u**j*D**(6-i-j) for j in range(2) for i in range(6)]
    hi=[r**i*v**j*D**(6-i-j) for j in range(2) for i in range(6)]
    def bounds(a,scale=10**20):
        left,right=0,0
        for x,y,z in zip(a.v,lo,hi):
            if x>0: left+=x*y; right+=x*z
            if x<0: left+=x*z; right+=x*y
        den=a.d*D**6
        return left*scale//den, -((-right*scale)//den)
    return bounds

def status(*msg):
    print(*msg)

raw=pathlib.Path(__file__).with_name("array_rank.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="3a7137a332790d6d8211d212ade709593f7821c46e88bff75407eec0b52e94f7"
data=json.loads(raw)
assert data['scale']==10**10
I=list(range(4))
P=[frozenset(p) for p in itertools.combinations(I,2)]
a,e=T/2,W/2
s=1+4*a*(1+a)*(a**2+a-1)
g=4/(s-1)
assert 4*a**2*(2*a**2-1)*(a**2+a-1)==1
assert e**2==1-a**2 and g==4*a*(2*a**2-1)/(1+a)
assert 1+4*a**2*e**2+g*(1+a)**2==s
assert 8*a*(1-2*a**2)+2*g*(1+a)==0
assert (2*a**2-1)/(2*e)  # nonzero derivative of Av x_00^2
bound=encloser(180)
status('Parameters [scaled floor, ceiling] x 10^20', {k:bound(v) for k,v in
    {'alpha':a,'sqrt':e,'s':s,'gamma':g,'score':(4+s)/16,'contact r':(a-e)**2,'derivative of orbit 1':(2*a**2-1)/(2*e)}.items()})
assert bound((a-e)**2)[1]<4*10**19
assert bound((2*a**2-1)/(2*e))[0]>0

# A variable is the tuple (player,row,column). A commutative monomial is a
# sorted tuple of such tuples. Edges use only adjacent transpositions and
# the player exchange, so their connected components are the full orbits.
v=[()]+[((p,i,k),(p,j,k)) for p in (0,1) for k in I for i in I for j in I if i<=j]
def cell(p,k):
    return [((0,i,0),(p,j,k)) for i in I for j in I]
H=[v,cell(1,0),cell(0,1),cell(1,1),[((0,i,0),) for i in I]]
def word(*xs): return tuple(sorted(x for block in xs for x in block))
def sq(p,i,k): return ((p,i,k),)*2
def successors(w):
    yield tuple(sorted((1-p,i,k) for p,i,k in w))
    for x in range(3):
        def sw(y): return 2*x+1-y if x<=y<=x+1 else y
        yield tuple(sorted((p,sw(i),sw(k)) for p,i,k in w))
classes={}
groups=[]
for i,u in enumerate(v):
    for v2 in v[i:]:
        seed=word(u,v2)
        if seed in classes: continue
        group=set([seed])
        stack=[seed]
        while stack:
            for h in successors(stack.pop()):
                if h not in group: group.add(h); stack.append(h)
        assert not group.intersection(classes)
        for h in group: classes[h]=len(groups)
        groups.append(group)
allwords={word(x,y) for x in v for y in v}
assert set(classes)==allwords
assert len(groups)==100 and classes[()]==0 and classes[sq(0,0,0)]==1
assert all(len(q) in (1,2,3,4,6,8,12,16,24,48) for q in groups)
status('Distinct monomials',len(allwords),'orbits',len(groups),
       'by degree',collections.Counter(len(next(iter(group))) for group in groups),
       'by orbit size',collections.Counter(map(len,groups)))

def solve(A,b):
    # Gauss elimination in the exact quotient. Sparse pivot choice favors
    # singleton rows and columns. Both RHS are solved in the same pass.
    n=len(A)
    assert len(b)==n and all(0<=j<n for row in A for j in row)
    assert all(len(v)==len(b[0]) for v in b)
    work=[({j:x for j,x in row.items() if x},rhs[:]) for row,rhs in zip(A,b)]
    back=[]
    while work:
        count=collections.Counter(j for row,_ in work for j in row)
        def pivot_options():
            for p,(row,_) in enumerate(work):
                m=len(row)-1
                for j,x in row.items():
                    yield (m*(count[j]-1),int(any(x.v[1:])),count[j]-1,m,p,j)
        *_,p,j=min(pivot_options())
        row,rhs=work.pop(p)
        q=inverse(row.pop(j))
        row={k:q*x for k,x in row.items()}
        rhs=[q*x for x in rhs]
        back.append((j,row,rhs))
        for y,t in work:
            if j not in y: continue
            coef=y.pop(j)
            for k,u in row.items():
                h=y.get(k,ZERO)-coef*u
                if h: y[k]=h
                else: y.pop(k,None)
            for k,u in enumerate(rhs): t[k]-=coef*u
        if n>=90 and len(back)%20==0:
            status('Exact pivots',len(back),'remaining entries',sum(len(y) for y,t in work))
    X=[None]*n
    for j,row,rhs in reversed(back):
        X[j]=[z-sum((x*X[k][h] for k,x in row.items()),ZERO) for h,z in enumerate(rhs)]
    for row,rhs in zip(A,b):
        assert [sum((x*X[k][h] for k,x in row.items()),ZERO) for h in range(len(rhs))]==rhs
    return X

def amplitudes(subset):
    # sqrt(2) times each contact amplitude. Group order follows the paper.
    out={}
    for p,S in enumerate((subset,set(I)-subset)):
        for i in I:
            for k in I:
                if k not in S: z=ZERO
                elif i==k: z=a-e
                elif i in S: z=a+e
                else: z=ONE
                out[p,i,k]=z
            assert sum(out[p,i,k]**2 for k in I)==2
        assert sum(out[p,i,i]**2 for i in I)==2*(a-e)**2
    return out
contacts=list(map(amplitudes,P))
def evaluate(w,z):
    x=ONE
    for var in w: x*=z[var]
    return x/2 if len(w)==2 else x
def basis(block):
    words=H[block]
    piv=data['matrices'][block]['pivots']
    assert piv==[[0,61,10,38,60,5],[],[4],[11,14],[1,2,3]][block]
    cols=[[evaluate(w,z) for w in words] for z in contacts]
    nonzero=[c for c in cols if any(c)]
    r=len(nonzero)
    assert len(piv)==r
    keep=[i for i in range(len(words)) if i not in piv]
    # Use the row-selected minor in its direct orientation. Compute
    # D*C*(E*C)^(-1), then test every column, including zero contacts.
    A=[dict(enumerate(c[i] for c in nonzero)) for i in piv]
    if r:
        inv=solve(A,[[ONE if h==i else ZERO for h in range(r)] for i in range(r)])
    L=[]
    for k in keep:
        y={k:ONE}
        for i in range(r):
            c=-sum((nonzero[h][k]*inv[h][i] for h in range(r)),ZERO)
            if c: y[piv[i]]=c
        for col in cols: assert sum((x*col[j] for j,x in y.items()),ZERO)==0
        L.append(y)
    assert len(L)==(75,16,15,14,1)[block]
    status('Block',block,'exact contact rank',r,'kernel equations',len(L),
           'nonzero coefficients',sum(map(len,L)))
    return L

def add(col,w,x):
    i=classes[w]
    col[i]=col.get(i,ZERO)+x
def hentry(out,block,i,j,x):
    w=word(H[block][i],H[block][j])
    if block!=4:
        add(out,w,x)
    else:
        add(out,w,2*x/5)
        for k in I: add(out,word(w,sq(0,k,k)),-x)

def compact(M): return {i:x for i,x in M.items() if x}

def eq(m):
    out={}
    add(out,v[m],-ONE)
    for k in I: add(out,word(v[m],sq(0,0,k)),ONE)
    return compact(out)

def weight_form(block,L):
    # Construct L^T W L as two matrix products in the independent basis.
    # First form W L via all entries of W, including its upper triangle.
    body=data['matrices'][block]['lower']
    n=len(L)
    assert len(body)==n*(n+1)//2
    tmp=[]
    for i in range(n):
        y={}
        for j,row in enumerate(L):
            a1,a2=max(i,j),min(i,j)
            c=body[a1*(a1+1)//2+a2]
            if c:
                for k,h in row.items(): y[k]=y.get(k,ZERO)+c*h
        tmp.append(compact(y))
    M={}
    for i,row in enumerate(L):
        for j,x in row.items():
            for k,h in tmp[i].items():
                M[j,k]=M.get((j,k),ZERO)+x*h
    out={}
    for (j,k),x in M.items():
        assert M.get((k,j),ZERO)==x
        if x: hentry(out,block,j,k,x/data['scale'])
    return compact(out)

def column(block,L,i,j):
    out={}
    for h,k in ((i,j),(j,i)) if i!=j else ((i,j),):
        for l,x in L[h].items():
            for m,y in L[k].items(): hentry(out,block,l,m,x*y)
    return compact(out)

def direct():
    # S has -1 diagonal and +1 elsewhere.
    def S(i,j): return -1 if i==j else 1
    out={0:s}
    for i,j,k,l in itertools.product(I,repeat=4):
        add(out,word(sq(0,i,k),sq(1,j,l)),K(-S(i,j)*S(i,k)*S(j,l),4))
    for p in range(2):
        for k in I:
            for l in I:
                if k==l: continue
                for i in I:
                    for j in I:
                        add(out,word(((p,i,k),(p,j,k)),sq(1-p,k,l)),-g/8)
    return compact(out)
def normalized():
    out={0:s-2}
    for p in range(2):
        for i in I:
            add(out,sq(p,i,i),ONE)
            for j in I:
                for k in I:
                    w=word(((p,j,i),(p,k,i)))
                    add(out,w,-g/8)
                    add(out,word(w,sq(1-p,i,i)),g/8)
    for i in I:
        for j in I: add(out,word(sq(0,i,i),sq(1,j,j)),K(1 if i==j else -1))
    return compact(out)

def dual_functionals():
    derivatives=[]
    for subset in P:
        u={}
        for p,S in enumerate((subset,set(I)-subset)):
            for i in I:
                for k in I:
                    if k not in S or i not in S: h=ZERO
                    elif i==k: h=1+a/e
                    else: h=1-a/e
                    u[p,i,k]=h
        derivatives.append(u)
    values=[]
    slopes=[]
    for group in groups:
        # Evaluate an arbitrary representative averaged over the six arrays.
        # Each array has equal multiplicity in the 48-fold group average.
        w=min(group)
        total=dt=ZERO
        for z,dz in zip(contacts,derivatives):
            x,y=ONE,ZERO
            for term in w:
                y=x*dz[term]+y*z[term]
                x*=z[term]
            total+=x
            dt+=y
        values.append(total/(6*(2**(len(w)//2))))
        slopes.append(dt/(6*(2**(len(w)//2))))
    assert values[0]==1 and slopes[0]==0
    assert values[1]==(a-e)**2/4 and slopes[1]==(2*a**2-1)/(2*e)
    assert slopes[1]!=0
    same=classes[word(sq(0,0,0),sq(1,0,0))]
    assert values[same]==slopes[same]==0
    return values,slopes,same

def moment(c,v): return sum((x*v[i] for i,x in c.items()),ZERO)

def verify():
    chosen=[tuple(x) for x in data['selected']]
    assert len(set(chosen))==len(chosen)==75
    equations=[eq(m) for m in data['equations']]
    assert len(equations)==23
    targets=[direct(),normalized()]
    change={0:K(2),41:3+g,42:6*g,45:3*(1+g),46:6*g,51:K(-3),55:K(-9),58:K(6)}
    rows=[eq(m) for m in range(81)]
    assert all(r in equations for r in rows)
    # Independence of the 23 retained columns follows from the square solve.
    for i in range(100):
        assert targets[1].get(i,ZERO)-targets[0].get(i,ZERO)==sum(
            h*rows[m].get(i,ZERO) for m,h in change.items())
    status('Raw and normalized objectives agree up to eight row multipliers')
    vals,slopes,same=dual_functionals()
    for c in targets: assert moment(c,vals)==moment(c,slopes)==0
    forms={}
    for block in range(5):
        L=basis(block)
        base=weight_form(block,L)
        assert moment(base,vals)==moment(base,slopes)==0
        for b,i,j in chosen:
            if b==block:
                assert 0<=j<=i<len(L)
                forms[b,i,j]=column(b,L,i,j)
        for c in targets:
            for i,t in base.items(): c[i]=c.get(i,ZERO)-t
        status('Assembled raw weight form',block)
    columns=equations+[forms[h] for h in chosen]
    for c in columns:
        assert moment(c,vals)==moment(c,slopes)==0
    status('Both independent left null vectors vanish on all columns and both targets')
    status('Negative control: dropping 0 and',same,'(x00^2 y00^2) leaves nonzero derivative annihilator, rank <= 97')
    M=[{j:col[i] for j,col in enumerate(columns) if i in col} for i in range(100)]
    b=[[c.get(i,ZERO) for c in targets] for i in range(100)]
    status('Solving 98 x 98 with two RHS, nonzeros',sum(len(y) for y in M[2:]))
    answer=solve(M[2:],b[2:])
    for i in range(100):
        for h in range(2):
            assert sum((x*answer[j][h] for j,x in M[i].items()),ZERO)==b[i][h]
    status('Rank 98, all 200 residuals identically zero, including all omitted entries')
    assert all(x==y for x,y in answer[23:])
    for m,(l,r) in zip(data['equations'],answer[:23],strict=True):
        assert r-l==change.get(m,ZERO)
    changed=[data['equations'][i] for i,(x,y) in enumerate(answer[:23]) if x!=y]
    status('Exactly equal 75 weight corrections, differing multiplier indices',changed)
    size=max(v.size() for row in answer for v in row)
    status('Maximum coefficient or denominator bit length',size)
    enc=encloser(size+128)
    mags=[max(map(abs,enc(x,10**20))) for x,_ in answer[23:]]
    assert max(mags)<10**14
    status('Max |delta|, rounded up x 10^20:',max(mags),'at',chosen[mags.index(max(mags))])
    for block in range(5):
        rows=collections.Counter()
        for key,mag in zip(chosen,mags):
            h,i,j=key
            if h!=block: continue
            rows[i]+=mag
            if i!=j: rows[j]+=mag
        z=max(rows.values(),default=0)
        assert z<1498*10**10
        status('Block',block,'perturbation absolute row sum <=',z,'x10^-20')
    status('Algebraic identities and bounds on the corrections passed.')

def leading(block,shift):
    vals=data['matrices'][block]['lower']
    n=(75,16,15,14,1)[block]
    assert len(vals)==n*(n+1)//2
    A=[]
    for i in range(n):
        row=[]
        for j in range(i,n):
            row.append(vals[j*(j+1)//2+i]-shift*(i==j))
        A.append([0]*i+row)
    den=1
    for j in range(n):
        num=A[j][j]
        if num<=0:
            return j,num
        for k in range(j+1,n):
            for m in range(k,n):
                v,r=divmod(A[k][m]*num-A[j][k]*A[j][m],den)
                assert r==0
                A[k][m]=v
        den=num
    return n,den

verify()
for block,n in enumerate((75,16,15,14,1)):
    change=collections.Counter()
    for j,a,b in data['selected']:
        if block==j:
            change[a]+=1
            if a!=b: change[b]+=1
    m=max(change.values(),default=0)
    k,d=leading(block,400000)
    print('Block',block,'positive minors',k,'final determinant bits',d.bit_length(),'max positions per row',m)
    assert k==n and d>0 and m<=7
print('All 121 leading principal minors positive for raw weights minus 4e-5 I.')
