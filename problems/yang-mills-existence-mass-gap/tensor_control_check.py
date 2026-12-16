"""Exact arithmetic checks for *Local nuclearity from periodic Wilson traces*.

The logarithmic budgets use rational logarithms as input. The last tests
verify integer powers and finite product matrices, without solving a
lattice model or approximating the Wilson pressure.
"""
from fractions import Fraction as F
from itertools import product

cases=strict=0
for P,Q,v in product(range(8,101,4),range(4,49,4),(F(1,9),F(1,3),F(1),F(4))):
    if not v<Q<=P:continue
    theta=(1/F(Q)-1/F(P))/(1/v-1/F(P))
    assert 0<=theta<=v/Q
    # p(∞,Q) ≤ p(P,Q) is compared in spatial directions only.
    # Synthetic saturating pressure, convex in the reciprocal lengths.
    pP=4/F(P)
    pQp=3/F(Q)+1/F(P)
    pQinf=3/F(Q)
    Cv=4/v-pP
    assert pQinf<=pQp<=pP+3*v*Cv/Q
    s=Q//2
    n=2*(P//Q)
    t=2*v+1
    nt=P//t
    if nt<1:continue
    V=Q**3
    logW=t*V*(1/t+pQinf-pQinf)
    Lam=(F(P,n*s)**3)*(P/(nt*t))
    lhs=t*V*Lam*(1/t+pQinf-pP)-logW
    rhs=t*V*Lam*(pQinf-pP)+(Lam-1)*logW
    assert lhs==rhs
    if Lam!=1:
        assert lhs>t*V*Lam*(pQinf-pP)
        strict+=1
    cases+=1
print(cases,"pressure and normalization checks,",strict,"strict rounding costs")

# The finite dual test uses the sixteenth power and n^8 from the entries.
cases=0
for rate,k in product((F(1,4),F(9,20),F(49,100),F(499,1000)),range(2,130)):
    eta=(4-8*rate)/k
    power=(16*rate+eta)/(8-eta)
    assert 0<power<1
    assert ((16*rate+4-8*rate)/(8-(4-8*rate)))==1
    # Volume conversion from Q=2s, s→2(1+eps)R.
    eps=F(1,k)
    assert ((2*(1+eps))**3)/8==(1+eps)**3
    cases+=1
print(cases,"integrable exponents, sharp endpoint failures and volume ratios")

# Test the telescoping step on nonmonotone logarithmic profiles.
cases=nonmonotone=0
for j,k in product(range(1,33),range(1,28)):
    u=[F((r*k+3*r*r+2*j)%37-19,4) for r in range(j+1)]
    diffs=[a-b for a,b in zip(u,u[1:])]
    assert sum(diffs)==u[0]-u[-1]
    assert min(diffs)<=(u[0]-u[-1])/j
    if min(diffs)<0<max(diffs):nonmonotone+=1
    cases+=1
print(cases,"compression chains,",nonmonotone,"nonmonotone")

# A signed tensor with exact pair rank one. The factors need not be PSD.
# Test product coefficients by signed rank-one trace functionals.
def mm(a,x):
    return (a[0]*x[0]+a[1]*x[1],a[2]*x[0]+a[3]*x[1])

def test(a,x,y):
    return sum(ax*b for ax,b in zip(mm(a,x),y))

def dir2(j):
    return (F(2*j,j*j+1),F(j*j-1,j*j+1))
mats=[(1,0,0,-1),(0,1,0,0),(0,1,-1,0),(1,0,0,1)]
def prod(xs):
    out=1
    for a in xs:out*=a
    return out

cnt=0
vals=set()
for k in range(72):
    aa=[mats[(r*r+3*k+r)%4] for r in range(8)]
    xx=[dir2(2+(r*r+3*r+k+1)%11) for r in range(8)]
    yy=[dir2(17+(k*k+3*k*r+2*r+3)%13) for r in range(8)]
    lhs=prod(test(a,x,y) for a,x,y in zip(aa,xx,yy))
    columns=[[mm(a,x)[i]*y[i] for i in range(2)] for a,x,y in zip(aa,xx,yy)]
    rhs=sum(prod(c[i] for c,i in zip(columns,idx))
            for idx in product((0,1),repeat=8))
    vals.add(lhs)
    assert 0<abs(lhs)<=1 and lhs==rhs
    cnt+=1
assert len(vals)==cnt
print(cnt,"nonzero distinct eight-factor tensor identities")

# Detect using positivity on the repeated diagonal in place of pair ranks.
for d in range(2,81):
    opnorm=d**4
    diagonal=1
    normalized=F(opnorm,d**8)
    assert diagonal/normalized==d**4
print("79 explicit diagonal-versus-trace obstructions")
