"""Outward intervals for mixed examples, adapting the arithmetic of the fourth-power paper."""

import math
from fractions import Fraction as F

S = 1 << 156


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def exact(a, b=None):
    z = object.__new__(I)
    z.lo = a
    z.hi = a if b is None else b
    require(type(a) == int and type(z.hi) == int and a <= z.hi, "interval")
    return z


def iv(q):
    return q if isinstance(q, I) else I(q)


class I:
    def __init__(self, v):
        a = F(v) * S
        self.lo = math.floor(a)
        self.hi = math.ceil(a)

    def __add__(self, b):
        b = iv(b)
        return exact(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return exact(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + -iv(b)

    def __rsub__(self, b):
        return iv(b) + -self

    def __mul__(self, b):
        b = iv(b)
        u = self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi
        return exact(min(u) // S, -((-max(u)) // S))

    __rmul__ = __mul__

    def rec(self):
        require(self.lo > 0, "reciprocal")
        return exact(S * S // self.hi, -((-S * S) // self.lo))

    def __truediv__(self, b):
        return self * iv(b).rec()

    def __rtruediv__(self, b):
        return iv(b) * self.rec()

    def sqrt(self):
        require(self.lo >= 0, "sqrt")
        return exact(math.isqrt(S * self.lo), math.isqrt(S * self.hi) + 1)

    def sq(self):
        a, b = self.lo, self.hi
        return exact(
            0 if a <= 0 <= b else min(a * a, b * b) // S, -((-max(a * a, b * b)) // S)
        )

    def abs(self):
        return exact(max(abs(self.lo), abs(self.hi)))

    def mark(self, n=51):
        t = 1 << n
        return (self.lo * t // S, -((-self.hi * t) // S))

    def loose(self, v):
        r = iv(v).hi
        return exact(self.lo - r, self.hi + r)

    def inside(self, a, b):
        return self.lo >= iv(a).hi and self.hi <= iv(b).lo


def near_one(t):
    # 2 atanh((t-1)/(t+1)), through degree 159.
    z=(t-1)/(t+1)
    require(z.abs().hi<=S//2,'log range')
    h=z*z
    r=I(0)
    for k in range(79,-1,-1):
        r=1/I(2*k+1)+h*r
    return (2*z*r).loose(exact(1))

ln2=near_one(I(2))

def logarithm(t):
    require(t.lo>0 and t.hi<=S*2,'log input')
    k=0
    while t.lo<S:
        t=t*2
        k+=1
    return near_one(t)-k*ln2

def entropy(p):
    z=I(0)
    for v in p:
        if v.lo==v.hi==0:
            continue
        z=z-v*logarithm(v)
    return z/ln2

def binary(x):return entropy([(1+x)/2,(1-x)/2])

def band(t,n=12):
    a=t.lo*10**n//S
    b=-((-t.hi*10**n)//S)
    return a,b


def full(t):
    return t.lo==t.hi==0 or t.lo>0

def law(mass,signal,minus0=None):
    joint=[]
    for i,(p,q) in enumerate(zip(mass,signal)):
        minus=(p-q)/2
        if i==0 and minus0 is not None:
            # The pure vector at the first R ray has X = +1.
            require(minus.lo<=minus0.lo<=minus0.hi<=minus.hi,"noise contribution")
            minus=minus0
        for v in ((p+q)/2,minus):
            require(full(v),'negative probability or unresolved zero')
            joint.append(v)
    require(sum(mass).lo<=S<=sum(mass).hi,'table normalization')
    mean=sum(signal)
    info=binary(mean)+entropy(mass)-entropy(joint)
    variance=sum((q-mean*p).sq()/p for p,q in zip(mass,signal) if p.lo>0)
    return info,variance

def sample(x,y,z,t,r):
    x,y,z,t,r=map(I,(x,y,z,t,r))
    p=1-r
    h=p*(1-t)
    m=(x.sq()+y.sq()+z.sq()).sqrt()
    require(h.lo>m.hi and 0<t.lo<=t.hi<S and r.inside(0,'1/2'),'state')
    vals=[p*t+r/6,(h+m)/2+r/6,(h-m)/2+r/6]+[r/6]*3
    rank=sum(q.lo>0 for q in vals)
    require(all(map(full,vals)) and sum(vals).lo<=S<=sum(vals).hi,'spectrum')
    al=[(1+m)/2,(1-m)/2]
    tau=[p*t/2+r/3]*2+[h+r/3]
    a=I('9/25')
    R=[p*t/2,p*t*a/2+h*(1-a),p*t*(1-a)/2+h*a]
    U=[p*t/2,-p*t*a/2+x*(1-a),-p*t*(1-a)/2+x*a]
    MX,va=law([v+r/3 for v in R],U,r/6)
    B=[I(0),I(3).sqrt()/2,-I(3).sqrt()/2]
    w=[1+24*b/25 for b in B]
    real=[(3*u-4*b)/5 for u,b in zip([I(1),I('-1/2'),I('-1/2')],B)]
    Q=[(p*t*(1+g)/2+h*(2-g)+r)/3 for g in w]
    V=[(p*t*d+z*(2-g))/3 for d,g in zip(real,w)]
    MZ,vb=law(Q,V)
    for ps,qs,target in [([v+r/3 for v in R],U,x),(Q,V,z)]:
        require((sum(qs)-target).lo<=0<=(sum(qs)-target).hi,'wrong mean')
        means=sorted((q/w for q,w in zip(qs,ps)),key=lambda t:t.lo)
        require(all(a.hi<b.lo for a,b in zip(means,means[1:])),'coincident means')
    quantum=entropy(al)+entropy(tau)-entropy(vals)
    gap=quantum-MX-MZ
    bx= x.inside(0,'1/4') and z.inside(0,'1/4')
    if bx:
        lower=(z.sq()*va+x.sq()*vb)/(20000*ln2)
    elif x.inside('.479','.481') and z.inside('.479','.481'):
        lower=(va+vb)/(50000*ln2)
    else:
        require(z.lo>=I('.9995').lo,'cap input')
        lower=(va+x.sq()*vb)/(500*ln2)
    require(gap.lo>lower.hi>0 and MX.lo>0 and MZ.lo>0,'strict bounds')
    return rank,band(MX+MZ),band(quantum),band(gap),band(lower)

rows=[
    ('.25','.12','.25','.32'),
    ('.48','.20','.48','.18'),
    ('.012','.01','.9995','.0001'),
]
if __name__=='__main__':
    expected = [(3,467638753645),(6,384626269623),(3,372576689061),
                (6,323198971375),(3,632960625),(6,900196730)]
    for i,row in enumerate(rows):
        for r in ['0','.0001' if i==2 else '.05']:
            rank,meas,quant,gap,bound=sample(*row,r)
            k,j=expected.pop(0)
            require(rank==k and gap==(j,j+1),'rank or bit interval')
            print('case',i,'noise',r,'rank',rank,'gap times 10^12',gap,
                  'measured',meas,'quantum',quant,'guarantee',bound,flush=True)
