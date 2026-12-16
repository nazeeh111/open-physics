"""Exact controls for projected information, closure and the transverse caveat."""
from fractions import Fraction as Q
from itertools import product
from math import comb,log

def h2(p):
    return -sum(float(q)*log(float(q),2) for q in (p,1-p) if q)

checks = 0
for k in range(1,12):
    p = Q(k,24)
    a = 1-2*p
    # B is a uniformly random sign, X_t=B times iid signs of mean a.
    # P is projection onto B and E is projection onto X_0.
    states = list(product((-1,1), repeat=2))
    prob = {(b,x): (1-p if b==x else p)/2 for b,x in states}
    X = {(b,x):x for b,x in states}
    B = {(b,x):b for b,x in states}
    def ip(y,z):
        return sum(prob[s]*y[s]*z[s] for s in states)
    def proj(y,f):
        return {s:ip(y,f)*f[s] for s in states}
    PX = proj(X,B)
    assert PX=={s:a*B[s] for s in states}
    EPX = proj(PX,X)
    PEX = proj(proj(X,X),B)
    assert EPX!=PEX
    assert ip(PX,PX)-ip(EPX,EPX)==a*a*(1-a*a)>0
    # The conditional density on n observed cells given B has square
    # integral against the *unconditional* window law at most two.
    for n in range(1,10):
        sq=Q()
        for j in range(n+1):
            plus = (1-p)**j * p**(n-j)
            minus = p**j * (1-p)**(n-j)
            sq += comb(n,j)*2*plus*plus/(plus+minus)
        assert 1 < sq < 2
        if n==1:
            assert sq==1+a*a
        checks+=1
# Replication only in time changes the entropy-per-four-volume to 1/n.
for n in (2,5,11,101,10001):
    hbits=n**3
    assert Q(hbits,n**4)==Q(1,n)
    assert Q(hbits,n**3)==1
# Quantizing a noisy identical label at many independent transverse sites
# leaves strictly positive conditional entropy per site after one sample.
assert 0<h2(Q(1,4))<1
print("finite noisy windows",checks,"noncommutation tests",11)
print("one-sample conditional entropy",h2(Q(1,4)),"bits")
print("time-replication controls",5)
