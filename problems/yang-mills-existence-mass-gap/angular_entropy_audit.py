"""Independent continuous angular comparison and scalar-realization checks."""
from fractions import Fraction as F
from math import exp, log, isclose


q,c=F(15,13),F(20,13)
assert 35+64/c-99/q==F(-46,5)
assert 35*q**4+64*(q/c)**4<99
a,L=log(float(q)),log(float(c))


def sign(x):
    return 35+64*exp(-(1+x)*L)-99*exp(-(1+x)*a)


l,r=3.,8.
for _ in range(60):
    mid=(l+r)/2
    if sign(mid)>0:
        r=mid
    else:
        l=mid
lam=(l+r)/2
assert abs(sign(lam))<1e-11 and lam>3


def kernel(s):
    n=1+lam
    if s<=a:
        return 35*exp(lam*s)*(1-exp(-n*s))/n
    return 64*exp(lam*s)*(exp(-n*s)-exp(-n*L))/n


assert kernel(0)==kernel(L)==0
assert all(kernel(j*L/200)>0 for j in range(1,200))
# Evaluate the integration-by-parts identity against power profiles.
for j in range(1,41):
    power=j/5
    size=10000
    val=0.
    for start,end in ((0,a),(a,L)):
        dx=(end-start)/size
        val+=sum(kernel(start+dx*(k+.5))*exp(-power*(start+dx*(k+.5)))
                 for k in range(size))*dx
    assert isclose((power-lam)*val,sign(power)/(1+power),rel_tol=8e-8,abs_tol=1e-11)

ends=0
logS=x=good=0.
for i in range(1,101):
    newer=lam+1/i
    bad=i*i*(1-3/newer)
    win=i*i-bad
    assert sign(newer)>0 and sign(0)<0
    x+=bad
    assert logS>=-3*x
    logS-=newer*win
    good+=win
    x+=win
    assert isclose(logS,-3*x)
    ends+=1
assert 0<3/lam-good/x<.005

# Tangent family for F(t)=1/(4t³) has S=t^(-3). The zero state plus
# integer multiplicities converges to the intended convex profile.
from math import floor
controls=0
for p in range(2,9):
    v=p**3
    tau=[F(k,8) for k in range(8,33)]
    terms=[(floor(exp(float(v/s**3))),float(3*v/(4*s**4))) for s in tau]
    for t in tau:
        wt=1+sum(g*exp(-float(t)*e) for g,e in terms)
        val=log(wt)/v
        target=float(1/(4*t**3))
        assert target-log(2)/v<=val<=target+log(1+len(tau))/v+1e-13
        controls+=1
    w=1+sum(g*exp(-p*e) for g,e in terms)
    assert 0<=log(w)/v<=1/(4*p**3)+log(1+len(tau))/v+1e-13
print("lambda",lam,"density",3/lam,"positive kernel, 40 integral comparisons,",
      ends,"sharp blocks,",controls,"finite tangent bounds")
