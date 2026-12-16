"""Exact finite controls on orbits, prime lifting, and trace extractions."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial, gcd, lcm

def order(x,q):
    return q//gcd(x,q)

# Pair multipliers at q=2. Components are (23,13,12) by omitted vertex.
basis=tuple(tuple(j for j in range(3) if j!=i) for i in range(3))
def transposed(m,i,j):
    p=list(range(3))
    p[i],p[j]=p[j],p[i]
    out=[]
    for u,v in basis:
        x,y=p[u],p[v]
        a=m[3-x-y]
        out.append((a if x<y else -a)%4)
    return tuple(out)

cases=paired_failures=0
for m,e in product(product(range(4),repeat=3), product(range(2),repeat=3)):
    orbit={m}
    for i,j in combinations(range(3),2):
        orbit.add(tuple((-a if r in (i,j) else a)%4 for r,a in enumerate(m)))
    target=set(product(*(range(a%2,4,2) if a%2 else (a,) for a in m)))
    if orbit!=target:
        assert all(a%2 for a in m)
        paired_failures+=1
        i,j=next((i,j) for i,j in combinations(range(3),2) if e[i]==e[j])
        orbit|={transposed(m0,i,j) for m0 in orbit}
    assert orbit==target
    cases+=1
print(cases,"q=2 oriented orbits,",paired_failures,"failures without permutation")
assert paired_failures==64

# Exact square lifting for the supported moduli and a failed excluded test.
cases=0
for q in range(3,97):
    squares={pow(i,2,q*q) for i in range(q*q) if gcd(i,q)==1}
    allsq=all(1+q*x in squares for x in range(q))
    assert allsq==(q%2==1 or q%8==0)
    cases+=1
print(cases,"square tests, q=4 and q=6 rejected")

# The addition step for a cyclic physical subgroup and primary lifting.
cases=0
for q in range(2,65):
    for h in range(1,q+1):
        if q%h:continue
        H=range(0,q,q//h)
        for x in range(q):
            if x in H:continue
            assert max(order(x+y,q) for y in H)==lcm(order(x,q),h)>h
            cases+=1
print(cases,"strict cyclic order increases")

cases=0
for p in (2,3,5,7):
    for a in range(1,5):
        q=p**a
        for ell in range(1,a+1):
            # The full subgroup p^(a-ell) mod p^(2a), at a fixed reduction.
            h=p**ell
            m=q//h
            liftset={m+j*q for j in range(q)}
            orbit={m*(1+j*q)%(q*q) for j in range(q)}
            assert len(orbit)==h and orbit<=liftset
            assert (orbit==liftset)==(ell==a)
            cases+=1
print(cases,"primary lifting comparisons")
cases=0
for coeff in product(range(4), repeat=9):
    a,b,c,d,e,f,g,h,i=coeff
    det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    if det%2==0:continue
    assert gcd(det,2**8)==1
    cases+=1
print(cases,"mod-2 bases invertible modulo 256")

# Full coefficient normalization and orthogonality on product subgroups.
cases=0
for q in range(2,30):
    for h in range(1,q+1):
        if q%h or gcd(h,q//h)>1:continue
        k=q//h
        single=range(0,q*q,k*k)
        assert len(single)==h*h
        for u in range(q*q):
            # Sum of a q²-th root over a subgroup, by a geometric series.
            phase_order=order(u*k*k,q*q)
            assert h*h%phase_order==0
            value=len(single) if phase_order==1 else 0
            assert F(value,h*h)==int(u%(h*h)==0)
            cases+=1
        assert F(q**3,h**6)*len(single)**3==q**3
        assert {x%q for x in single}==set(range(0,q,k))
        assert sum(x%q==0 for x in single)==h
print(cases,"unitary-divisor Fourier normalizations")

# Positive moment extraction. First-power limits can lose mass.
for n in range(2,51):
    assert n*F(1,n)==1 and n*F(1,n)**2==F(1,n)
base=(F(1),F(3,4),F(3,4),F(1,2))
cases=0
for d in range(1,6):
    for u in range(1,17):
        x=F(u,d)
        if (x*factorial(5)).denominator!=1:continue
        target=sum(y**int(x*factorial(5)) for y in base)
        for l in (2,3,4,5):
            power=x*factorial(l)
            if power.denominator!=1 or power<2:continue
            refined=tuple(y**(factorial(5)//factorial(l)) for y in base)
            assert sum(y**int(power) for y in refined)==target
            cases+=1
print(cases,"exact factorial-base comparisons and escaping first moments")
