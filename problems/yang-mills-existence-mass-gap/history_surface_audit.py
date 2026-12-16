"""Posterior width and conditional independence checks with exact probabilities."""
from fractions import Fraction as Q
from itertools import product

layers=0
for k in range(2,15):
    ell=[Q(1,3**i) for i in range(k+1)]
    for m in range(k):
        d=Q(1,2**m)
        for i in range(m,k):
            w=d+sum(ell[m:i])
            wn=d+sum(ell[m:i+1])
            assert w+ell[i]==wn
            # The next shell construction from starting level m+1 is nested.
            smaller=Q(1,2**(m+1))+sum(ell[m+1:i+1])
            assert smaller<wn and wn<d+Q(3,2)*ell[m]
            layers+=1
for b in range(2,150):
    D=b**30
    assert D**4>=b**120
    assert (4*D)**5>=b**150

# U,V are independent given S. Extra observed shell T is a noisy
# function of S alone in the good case, and U xor V in the bad case.
def check(kernel):
    violations=0
    for p,q,r in product(range(1,5),repeat=3):
        for s,t in product(range(2),repeat=2):
            j={}
            for u,v in product(range(2),repeat=2):
                px=Q(p if s else 5-p,5)
                py=Q(q if s else 5-q,5)
                z=kernel(s,u,v)
                pt=Q(r if z else 5-r,5)
                j[u,v]=(px if u else 1-px)*(py if v else 1-py)*(pt if t else 1-pt)
            violations+=j[0,0]*j[1,1]!=j[0,1]*j[1,0]
    return violations
assert check(lambda s,u,v:s)==0
bad=check(lambda s,u,v:u^v)
assert bad==256
# Conditional information about a Y-measurable bit is zero only if
# the observation of Y's exterior already determines that bit.
counts=0
for truth in product(range(2),repeat=4):
    for ext in range(2):
        p=Q(truth[2*ext]+truth[2*ext+1],2)
        assert (p*(1-p)==0)==(truth[2*ext]==truth[2*ext+1])
        counts+=1
print("nested widths, good shell failures, XOR failures",layers,0,bad)
print("conditional bit controls",counts)
