"""Finite exact controls for the signed deletion and nested grid argument."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

full=15
def subs(mask):
    x=mask
    while x:
        yield x
        x=(x-1)&mask

# Signed atomic weights. Labels are fixed once, independent of retained set.
@lru_cache(None)
def gas(mask):
    if not mask:
        return Q(1)
    return sum((atom(s)*gas(mask^s) for s in subs(mask) if s&(mask&-mask)),Q())
def atom(s):
    return Q(30+s%3,31) if s.bit_count()==1 else Q((-1)**(s%2),125+s)

def logconv(values):
    out=[Q(0)]*16
    for s in range(1,16):
        anchor=s&-s
        out[s]=values[s]-sum(out[d]*values[s^d] for d in subs(s)
                              if d!=s and d&anchor)
    return out

def expconv(values):
    out=[Q(1)]+[Q(0)]*15
    for s in range(1,16):
        anchor=s&-s
        out[s]=sum(values[d]*out[s^d] for d in subs(s) if d&anchor)
    return out

assert all(gas(mask)>0 for mask in range(16))
tests=cancel=broken=0
for a,b in product(range(1,16),repeat=2):
    if a&b:
        continue
    p=[gas(s&~(a|b))*gas(s) for s in range(16)]
    q=[gas(s&~a)*gas(s&~b) for s in range(16)]
    d=[x-y for x,y in zip(logconv(p),logconv(q))]
    for s,v in enumerate(d):
        if not s&a or not s&b:
            assert v==0
            cancel+=1
    for pm,x,y in ((1,p,q),(-1,q,p)):
        coeff=expconv([pm*z for z in d])
        for s in range(16):
            assert x[s]==y[s]+sum(coeff[r]*y[s^r] for r in subs(s))
            tests+=1
    # Treating the pair of partition functions as though one could add
    # their separate convolution logarithms loses every joined term.
    if p[full]!=q[full]:
        broken+=1
assert broken

# Simultaneous coarse seam offset in one coordinate. There need not be
# an offset retaining all centers. Weights count every later request too.
M=113
weights=[1+(17*i)%79 for i in range(M)]
def far(x,o):
    return min((x-o)%M,(o-x)%M)>=2
held=[sum(weights[i] for i in range(M) if far(i,o) and far(i+29,o))
      for o in range(M)]
assert max(held)<sum(weights)
assert sum(held)==(M-6)*sum(weights)
assert 2*max(held)>=sum(weights)
checks=invalid=0
# Older reflected locations differ only by sign modulo a new side when
# their seam positions are multiples of that side.
for center,s1,s2 in product(range(13),range(5),range(7)):
    z=2*M*s1-center
    z=2*M*s2-z
    assert z%M in (center%M,(-center)%M)
    checks+=1
    invalid+=(z+2)%M not in (center%M,(-center)%M)
assert invalid
print("signed convolutions",tests,"cancellations",cancel,"wrong product controls",broken)
print("weighted offsets",M,"nested residues",checks,"nondivisible controls",invalid)
