"""Formal monomial comparison for oriented color counts and thermal powers."""
from itertools import combinations,product
from math import comb

def check_terms(d,q,i,j):
    letters=frozenset(range(d))
    # Monomials are represented by the set of their variables.
    mi={letters-set(a) for a in combinations(letters-{i},q)}
    mj={letters-set(a) for a in combinations(letters-{j},q)}
    m={a-{j} for a in mj}
    c={letters-{i,j}-set(a) for a in combinations(letters-{i,j},q-1)}
    assert len(c)==comb(d-2,q-1)
    assert c<=m and c
    frozen={a|{i} for a in c}
    moving={a|{j} for a in m-c}
    assert not frozen&moving and frozen|moving==mi
    assert {a|{j} for a in m}==mj
    assert mi!=mj
    assert all(len(a)==d-q-1 for a in c)

terms=0
for d in range(2,11):
    for q in range(1,d):
        for i,j in product(range(d),repeat=2):
            if i==j: continue
            check_terms(d,q,i,j)
            terms+=1
print("rectangular polynomial checks",terms)
powers=0
for d,q,n,b in product(range(2,7),range(1,6),range(2,6),(2,3)):
    if q>=d: continue
    v=n**d
    M=comb(d-1,q)*n**(d-q-1)
    A=comb(d-2,q-1)*n**(d-q-1)
    assert A>=1 and M>=A
    lam=b**M
    lower=b**(M-A)
    copies=(d-1)*b**(n*A)
    assert lam**n+copies*lower**n==d*b**(M*n)
    for t in range(2,2*n+2):
        # Multiplicity is essential. A trace using only one copy
        # would incorrectly predict a smaller partition function.
        z=lam**t+copies*lower**t
        assert z==b**(M*t)+(d-1)*b**(M*t+A*(n-t))
        assert z>lam**t+lower**t
        if t<n:
            assert z>=lam**t*b**(n-t)
        powers+=1
print("thermal trace and multiplicity checks",powers)
