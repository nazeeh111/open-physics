# Signed comparisons and simultaneous stopping

Stack+ packet **98c921c6f0c7547eb752d439e94b78a3232303d577c42983f6d43603deaf06ba** in work/dynamics-resume verified against high-moments.tex SHA-256 **79cd886b79b8c721ccfc851f660a78a0dff619866a2563bffcdf1d7626e4c439**. I checked Sections 3 and 4 and their use in the following stopping estimates, including the cited prescribed-set comparison and joined partition bounds in central-repairs and collar-information.

**Decision.** The signed comparison, nested-grid and stopping arguments pass under the stated single-insertion estimates on a common history. The bound is on expectations of the marked product with the indicated coarse multiplier. It does not replace the marked factors by their absolute values in the original expectation. This distinction remains necessary in using the result for transfer operators.

## Geometry and signed deletions

With $b\ge\exp(10\sqrt{\log(k+2)})$ one has $\log k\le(\log b)^2/100$ and $\log R_k\le\sqrt b$. Thus the order-$D_j$ windows are much smaller than the available spacing once $b_j\ge2b_l$. If $k\le b_j$ the stated powers of $k b_j$ are bounded by $b_j^{60}$, and otherwise $R_k$ dominates every required power. These estimates leave room for the $b^3 B$ multiplier on routed walks.

The partition sums must be evaluated on the same fixed geometry and the same auxiliary repair values for every retained set. With this convention removing a set is exactly the operation of forcing unit-weight singleton terms there. The original data of a repaired nonincident component can still enter a coefficient, but the coefficient is unchanged because those data are fixed throughout. The joined partition is needed for the ordinary product of two partition sums. One may then exponentiate for subset convolution and compare the two products by exponentiating the difference of their joined weights. Missing either terminal deletion set makes that difference zero by relabeling the two copies. A surviving connected route uses only index corners in the present set and its incidence routes. The extra two correction reads of the earlier general terminal comparison are unnecessary because the terminals here are index deletions themselves.

The weighted route estimate in each partition gives the required decay of the difference after the density test. A singleton forced to weight one can be treated as an absent index in the corresponding absolute tree sum. Deleting any further list costs at most two copies of the prescribed exponential bound in the ratio. Choosing the fixed density coefficient large pays these costs with decay left for visiting the first corner of each successive box. The ordered increments cost $O(B^4)$ per visited corner, summable against the remaining per-box penalty.

For simultaneous small witnesses the respective corner sets are disjoint by the separation and the truncation of the individual walk lengths. Any failure of the sparse mixed-comparison hypothesis would require a set with box count at least $D_j/(K_0 b^3 B)$, greater than $(kb)^{10}$. Appending the walk from the chosen center to its first corner costs at most $(kb)^{20}$, negligible compared with the separation. This contradicts the initial exclusion. Applying the integrated comparison just once to the prescribed union of all witness boxes is valid conditionally on the earlier levels. The sum over possible separate lists can subsequently forget disjointness. In particular this step does not assume the witness events are independent.

## Nested grids and the stopping tail

The outer radius at a finer requested level, including its halo, fits within a single earlier step by the geometric decrease $a_{i'}/a_j\le3^{-(i'-j)}$ and the stated spacing. At a common level the inner radius is much larger than the reflection cell, and an annular representative and the cluster of later requests at the same center can therefore be put in different cells. Different centers use the larger separation bound. The first offset is chosen with the weight of the entire list of requests at each center. Keeping at least half that weight follows by the expectation bound. No offset is required to retain every center.

The first reflection already separates the factors for different remaining centers. In the descendants of any one such factor, earlier seams are multiples of the new side in lattice units. Reflection about them leaves only the two possible residues up to sign for each basepoint and the center. The available offset avoids all these residues in all coordinates. Distinct reflected groups still lie in separate fine cells since their centers are separated by the old margin. Each child replication contributes the preceding number of identical costs, which cancels the preceding reciprocal root. There is no repeated loss of half the request weight. The plaquette choices contribute only $O(\log k+\log v)$ to the log count per center-level pair.

A failed walk test off the large exceptions supplies at least $\sqrt{n/C}$ originally marked boxes. The fixed-size neighborhood of radius $5q_j$ contains only a bounded number of corners. Hence the lower radius follows once $K_1$ is large. The upper radius follows from $M_j B_j n/\varepsilon+2 q_j\le (k b_j)^{20}$. Allocating failures to the ratio or walk alternatives and retaining the larger count loses a bounded factor. The ratio estimates can be applied in reverse order by conditioning because the earlier tests and their common repair variables are measurable before each later test. The exponent from either branch absorbs the allocation count, the spacing and the exceptional-event bound, leaving the stated $m v S_v^{4/3}$ power.

The binomial sum over centers exceeding one resolution threshold is paid by the same scale cost. The exponents $2(1+u)^2$ have reciprocal sum $\pi^2/12<1$, so a constant extra factor completes Hölder. Their growth and $M_{2v}$ are absorbed by $v S_v^{4/3}$ uniformly above the starting index. The preliminary one-label moment at the much larger threshold $R_k$ uses $H_j^{1/25}\ge k$ there, and the conditional one-step estimates later absorb the resulting high cost. The varying active set in the product telescope is already known at the preceding level. A direct optional stopping identity for the product would not follow.

## Controls

The script below checks 1,600 exact signed convolution equalities, 498 missing-terminal cancellations and 50 failures of the surrogate multiplication rule. The initial weighting example has no offset retaining all 113 centers, but the weighted argument retains the required fraction. All 455 nested residue calculations hold under divisibility and fail in the displaced-seam control.

```python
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
```
