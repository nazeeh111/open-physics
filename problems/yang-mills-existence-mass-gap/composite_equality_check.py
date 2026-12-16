"""Finite arithmetic controls on parity kernels and the lifted characters."""
from itertools import product
from math import gcd

def units(q):
    return tuple(i for i in range(q) if gcd(i,q)==1)
def gen(q,h):
    return tuple((q//h)*i for i in units(h))
def odd(q):
    while q%2==0:q//=2
    return q
def v2(q):
    a=0
    while q%2==0:q//=2;a+=1
    return a

# Nonzero mod-2 characters whose kernels are invariant under cycling.
chars=list(product((0,1),repeat=3))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%2
kernels=[]
for c in chars[1:]:
    if all(dot(c,x)==dot(c,x[1:]+x[:1]) for x in chars):kernels.append(c)
assert kernels==[(1,1,1)]
assert all(dot(kernels[0],x)==0 for x in chars if sum(x)==2)
print("one invariant nonzero binary character, all two-generator bits allowed")

cycles=0
for q in (2,4,6,10,12,14,18,20,22,28):
    for h in range(2,q+1,2):
        if q%h:continue
        gs=gen(q,h)
        for b in product(gs,repeat=3):
            moved=(-b[1],-b[2],b[0])
            lam=[]
            for x,y in zip(b[:2],moved[:2]):
                lam.append(next(r for r in units(q) if (r*y-x)%q==0))
            lam.append(pow(lam[0]*lam[1],-1,q*q))
            assert all((x-r*y)%q==0 for x,y,r in zip(b,moved,lam))
            assert lam[0]*lam[1]*lam[2]%(q*q)==1
            assert all(r%2 for r in lam)
            cycles+=1
print(cycles,"generator-cycle restorations at binary and odd factors")

cases=swaps=half=lta=twos=0
for q in (2,4,6,10,12,14,18,20,22,28,30,36):
    a=v2(q)
    for h in range(2,q+1,2):
        if q%h:continue
        ell=v2(h)
        gs=gen(q,h)
        for x,y in product(gs,repeat=2):
            for t,s in product(range(4),repeat=2):
                X=x+t*q;Y=y+s*q
                assert (q*x)%(q*q)!=0
                if ell<a:
                    assert (a,ell)==(2,1)
                    assert X%8 in (2,6)
                    assert (X*(1+q))%8==X%8
                    assert h%4!=0
                    lta+=1
                else:
                    m=2**(a+1)
                    phase=(X+Y)%m
                    assert ((1+q)*X+Y)%m!=phase
                    assert ((1+q)*X+(1+q)*Y)%m==phase
                    half+=1
                    if a==1:
                        assert (-X+Y)%4==(phase+2)%4
                        assert Y%2==X%2==1
                        swaps+=1
                    if a==2:
                        xp=(x+2*odd(q))%q
                        assert xp in gs
                        assert (2*xp-2*x)%8==4
                        assert (2*(xp-x))%q==0
                        twos+=1
                cases+=1
print(cases,"lift checks,",lta,"strict subprimary,",half,
      "full binary,",swaps,"signed exchanges,",twos,"squared phase tests")

n=0
for p in (2,3,5,7,11,13):
    for a in range(1,8):
        for ell in range(1,a+1):
            assert (p**(2*a)<=2*p**(2*ell))==(a==ell)
            n+=1
assert 2**2<=2*2**1
print(n,"two-coordinate primary tests and a failed one-coordinate comparison")
