# Independent review of selected rectangular preparations

Stack+ packet **77467a74e09f2ea7e2aa47f17157c7bdf43b0e9aaf3a2fb0a33298f114176918** verified against current source in work/trace-resume. SHA-256 of surface-entropy.tex was **c61f2bf5802e2e7d879628e6fdfc909a3f2f5156c695c62c9a2100c5a3e1402c**.

**Decision.** Sections 2 and 5 pass under the given trajectory and geometric hypotheses. I checked also the use of the resulting entropy in Section 6. Constants need only be uniform over regulators, characters and tilings for fixed observation level and fixed aspect-ratio bound. I did not independently prove the repair results of Sections 3 and 4 in this audit.

## Inputs and limits

I compared with posterior-information.tex Sections 2 and 8, conditional-locality.tex Section 5, central-repairs.tex Section 5, and my previous comparison with revision 319ecd527424 of the October submission. The law used here is the density at a single fixed level strictly below the finest. It includes the last independent draw, so conditioning on the predictors and all exterior draws gives the finite-set upper and lower density bounds and the required modulus of continuity. The likelihood ratio of a replacement of k output links is bounded by $\exp(C b k)$ for each fixed predictor array, hence also after mixing. The read radii in the additive sum include the cost of selectors and the extra step for a flag, and the hypotheses give exactly the support exponent 100 used in the argument. No comparison between couplings at different periods or a statement about arbitrary solutions of the renormalization equations is needed.

At the three thresholds the selected bad plaquette costs at least $c H^2/\log b$ from either branch of the clipped action. Multiplying the divisor by a fixed power of $C_0$ only alters $c$. The reference small-link box of radius $b^{-1}$ has negative log mass $O(\log b)$ per output link, with negligible direct and path terms and no forced inventories. Thus a cell of polylogarithmic side has lower normalization cost $H^{o(1)}$. The other error allowance of the one-grid proof, of order $H^{1/8+o(1)}$ per cell, is also negligible compared with the saved exponent. Thinning at distance $q_s$ uses bounded packing for disjoint copies of the box lists. Choosing one offset of the disseminating grid puts a fixed fraction of the retained plaquettes at distance at least twice the dependence radius from all seams. Counting the possible plaquette representatives costs $O(\log b)$ per original box. This yields the stated exponent uniformly in bounded positions.

The conditional expectation of the invariant character weight at level r is invariant under physical integer translations. Approximating it after translating the cylinder is legitimate in $L^1$ of the limiting law. On a finite torus the replacement of the original indicator by the empirical average can be transferred back to a difference of two cylinder weights by exact translation invariance. Both cylinders are continuous at each fixed translation, and the empirical average is bounded. Consequently there is no implicit use of weak convergence on a discontinuous bad event. In the p-th moment, the repeated-index terms are bounded by $\binom p2/m$. For fixed w the mass factor after normalization is $w^{-1/p}$. Taking the replication count to infinity first and p to infinity second eliminates this factor. Keeping the arbitrary-list factor $2/w$ until the distant tails have been removed is essential. These operations all occur before allowing the character neighborhoods to shrink.

## Rectangle exchange

The finite source map is a literal coordinate involution. Writing the product input density as f and the map as S gives the projected entropy upper bound $\int f \log(f/(f\circ S))$. A vanishing tilt presents no absolute-continuity problem because it is invariant under S on its own source. For the first two fields the potential terms need only be defined on each tile. For each further pair, the exterior term is exactly unchanged, and its two interior terms cancel the corresponding pair from the first two fields. This proves the log-ratio cancellation for each sample even with period-dependent potentials and no alignment of the long-range terms.

For the first field the lists use one source. For the assembled field, each tile has only finitely many positions of the relevant box lists relative to its translated cylinder at fixed L and r. This includes arbitrary choices of integer subdivision lengths. The slack in $h/2$ for each nonempty list is strictly positive on this finite collection, so all sublist probabilities eventually satisfy the slack bound at once. The product over tiles is valid by the stipulated independence. The separate preparations can have the arbitrary-list factor $2/w$ because their costs are summed in expectation after the individual limiting bound. Each remaining two-piece comparison has at most one tilted source. In particular the unconditional exceptional count is never multiplied by $(2/w)^{\#\mathrm{tiles}}$. Each error per rectangle is bounded by $C_r(L/a)^3$, and $P^{-4}\#\mathrm{tiles}\le L^{-4}$.

Uniform convergence on each fixed shape follows by compactness from the equicontinuous positive fixed-set densities. The change in entropy against Haar is an exact sum over tiles. The energy change under maximal coupling divided by $P^4$ is at most $4Cb a^{-4}$ times the largest one-tile TV distance. No full-product TV convergence is used. The ordered passage is finer mesh, then longer period, then cylinder approximation at fixed tilt mass, then character selection. The independent labels in the tail corollary leave the same unconditional product and add exactly the sum of the one-piece mutual informations by the chain rule. No uniform conditional tail cost or tail triviality follows.

## Discriminating test

The script below runs exhaustive arithmetic on 65,536 assemblies of four binary coordinates with three unequal cyclic intervals, coupled weights and one tilt admitting zeros. It checks the exact product marginal, involution and pointwise log-ratio cancellation by rational arithmetic. Allowing the tilt to see one swapped bit breaks 16,384 equalities on the original support. The projected and full entropies are 0.07224281196212358 and 0.16071063203089495. A second test with a rare label of mass 1/257 obtains the conditional chain-rule identity within $2.3\,10^{-16}$ with independent labels and an error 0.0019923376660730963 with linked labels.

```python
"""Exact swap weights and logarithmic information tests for a finite alphabet."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import log

space = list(product((0, 1), repeat=4))
# One cyclic interval of length two and two singletons.
tiles = ((3, 0), (1,), (2,))
def bits(x, a):
    return tuple(x[j] for j in a)
def wt(x):
    return 2**sum(x) * 3**sum(x[j]*x[j-1] for j in range(4)) + (sum(x)==2)
def tilt(x, i):
    a,b = [j for j in range(4) if j not in tiles[i]][:2]
    return ((1-x[a]) if i == 0 else 1+((i+3)*x[a]+x[b])%7)
def swap(z):
    x,*ys = map(list,z)
    for y,a in zip(ys, tiles):
        for j in a:
            x[j],y[j] = y[j],x[j]
    return tuple(tuple(v) for v in (x,*ys))
def weight(z):
    a = wt(z[0])
    for i,v in enumerate(z[1:]):
        a *= wt(v)*tilt(v,i)
    return a
def isol(x,a):
    return wt(tuple(b if j in a else 0 for j,b in enumerate(x)))
def interaction(z):
    p = Q(wt(z[0])*wt((0,)*4)**(len(tiles)-1),1)
    for x,a in zip(z[1:],tiles):
        p /= isol(z[0],a)
        p *= Q(wt(x)*wt((0,)*4), isol(x,a)*isol(x,set(range(4))-set(a)))
    return p
targets = [defaultdict(int) for a in tiles]
for i,a in enumerate(tiles):
    for x in space:
        targets[i][bits(x,a)] += wt(x)*tilt(x,i)
obs = defaultdict(int)
joint = total = failures = 0
for z in product(space, repeat=4):
    zp = swap(z)
    assert swap(zp)==z
    x = zp[0]
    p,q = weight(z), weight(zp)
    assert (p==0)==(q==0)
    if not p:
        continue
    assert Q(p,q) == interaction(z)/interaction(zp)
    # A tilt depending on the part being swapped would spoil the identity.
    failures += (1+z[1][0]) != (1+zp[1][0])
    obs[x] += p
    total += p
    joint += p*log(p/q)
base = sum(map(wt,space))
marginal = 0.0
for x in space:
    target = base
    for i,a in enumerate(tiles):
        target *= targets[i][bits(x,a)]
    assert obs[x] == target
    marginal += obs[x]*log(obs[x]*base/(total*wt(x)))
assert 0 < marginal < joint and failures
print("assemblies",len(space)**4,"spoiled-tilt controls",failures)
print("projected versus joint entropy",marginal/total,joint/total)
# Conditional product mixture identity. Independent tile labels, each with
# probability of the rare label 1/257. Dependence would break factorization.
def dkl(p,q):
    return sum(float(x)*log(x/y) for x,y in zip(p,q) if x)
def factors(x,i):
    return [Q(x,257),Q(257-x,257)] if i else [Q(x,37),Q(37-x,37)]
def tensor(t,u):
    return tuple(x*y for x in t for y in u)
v = (Q(1,257),Q(256,257))
laws = ((factors(6,0),factors(17,0)),(factors(253,1),factors(5,1)))
av = [tuple(v[0]*p+v[1]*q for p,q in zip(*l)) for l in laws]
mi = sum(float(v[i])*dkl(l[i],a) for l,a in zip(laws,av) for i in range(2))
target = (Q(3,10),Q(1,10),Q(2,10),Q(4,10))
conditioned = sum(float(v[i]*v[j])*dkl(tensor(laws[0][i],laws[1][j]),target)
                  for i,j in product(range(2),repeat=2))
predicted = mi+dkl(tensor(*av),target)
assert abs(conditioned-predicted)<1e-14
linked = sum(float(v[i])*dkl(tensor(laws[0][i],laws[1][i]),target) for i in range(2))
assert abs(linked-predicted)>1e-6
print("conditional chain rule error",abs(conditioned-predicted))
print("linked-label discrepancy",abs(linked-predicted))
```
