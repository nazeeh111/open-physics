# Decimated entropy and thermal pressure audit

The current Stack+ packet **1e3f61f7d63e1c34ea22421216ff5c965b82ed3dec26c42f5b4638915c4ec4bb** verified in work/infrared-resume with SHA-256 **26490edfc5b6d592eb08e731b23fdc28e79d05c436906ecde44515822ae47f5f** for thermal-separation.md. The entropy, chain-rule, pressure exponents and ordered limits pass as a conditional argument. The trace decay hypothesis itself remains open.

## Pressure comparison

The diagonal envelope on each gap splits into one factor on each neighboring slab. Integration of the open slab uses the corresponding two endpoint functions and the normalized transfer contraction. The resulting mass is at most the geometric mean of the two diagonal traces. Multiplication over all slabs counts each trace once. The original thermal denominator is at least one. Thus the density ratio to a product reference is bounded by the indicated trace power. This remains true after the independent stochastic maps on separated enlarged slabs. The entropy comparison uses data processing followed by minimization over product reference laws, with all constants in spatial-volume units.

For the product of selected tiles, each regular tile contributes the same one-cube total correlation. Grouping all transverse regular tiles into the same layer does not change that sum, because they are independent under this comparator. The residual layers are omitted. The number of layer positions grows as $nm$ while there are $n^4$ regular tiles. The surface term thus contributes $O_r(L^3)$ and the normalized trace term $mL^3 p(t)$ after division by the tile count. The mesh limit precedes the period limit at fixed observation level, physical cube and time separation. No approximation with $L=L(P)$ is needed.

## Sparse entropy

When doubling one coordinate, the two interleaved subarrays have equal marginal entropies. Their mutual information divided by the original number of array points is exactly the entropy-rate gain in the limit. The cost of the layer estimate per marker is $O((s')^3p(s'/32))$. The surface term disappears by taking the cube size to infinity first, at fixed spacing $s'$ and fixed test. The finite-alphabet lexicographic chain bounds agree by the usual finite-past approximation and monotone conditioning. For increasing dyadic spacings the strictly earlier grid points form nested sets. Their local observations eventually avoid every fixed finite link set. Thus their intersection lies in the two-sided tail, and the reverse-martingale bound has the required direction. In the other direction the full tail information of the enlarged cube is $O_r(L^3)$ at fixed spacing. This establishes equality of the decimated limiting rate with the conditional single-mark entropy. The dyadic sum may diverge, in which case the proposed lower bound is automatic.

## Pair separation and scaling

With $J$ the two indicated strips in each time period, the interior $D$ and remainder $U$ of the cube are separated by at least $4t$. Conditioning on the entire exterior of the cube is part of the information estimate. The layers for $(A,J)$ and $(B,J)$ use separate applications of the parallel estimate, each with at least $5t$ separation before the fixed trajectory halo. Sending the cube size to infinity at fixed t removes the exterior cost per pair. It is the full exterior cost, which is bounded as in the shell proof by a fixed-width collar with bounded conditional density and the remaining conditional information.

Revealing both past lists is essential. The equality used in the argument follows by writing the entropy of each pair given its full past and $R$ as the sum of its two conditional entropies minus its conditional mutual information. Summing the latter gives at most $I(A;B\mid R)$ by further conditioning in the two separate marginal chains. The two array entropy deficits, two costs against $R$ and one conditional array mutual information expand to exactly the claimed quantity. The joint conditioning in the Hellinger estimate contains the full tail and supports the residual estimate by conditioning one mark at a time.

Writing $\theta=1/2-1/p$, Cauchy–Schwarz and concavity after averaging yield the $D(t)^{2\theta}$ contribution, while the residual pairing information costs its $\theta$ power. The latter is negligible against all inverse powers of t. The localized average has norm at most $t^{-2+o(1)}$ in the required moment space and negligible projection onto the tail by the separate Pinsker result. The physical stress lower bound yields $t^{-8-o(1)}$ at the paired separation. Consequently $D(t)\ge t^{-4/(1-2/p)-o(1)}$. Taking p large first to approach any exponent $4+\eta$ requires the same physical extraction and threshold at those different retained levels. The conclusion $0<m<\infty$ for faster pressure decay uses simplicity of the vacuum, a nonzero complement and its exhaustion by bounded positive spectral intervals.

## Controls

The script checks 48 chains using exact positive integer weights and floating logarithms to tolerance $10^{-11}$. All 48 fail the comparison when the opposite prior list is dropped. It also verifies 31 moment exponents and 156 layer normalizations by rational arithmetic.

```python
"""Finite exact-weight controls of the two-list entropy chain."""
from collections import defaultdict
from functools import lru_cache
from itertools import product, permutations
from math import log
from fractions import Fraction as Q
from random import Random

rng=Random(617983)
states=list(product(range(2),repeat=8))
A=(0,1,2)
B=(3,4,5)
T=(6,)
R=(6,7)
checks=failures=0
for trial in range(8):
    weights=[rng.randrange(1,40) for x in states]
    total=sum(weights)
    @lru_cache(None)
    def h0(arr):
        d=defaultdict(int)
        for x,v in zip(states,weights):
            d[tuple(x[u] for u in arr)]+=v
        assert sum(d.values())==total
        return -sum(v*log(v/total)/total for v in d.values())
    def h(arr):
        return h0(tuple(sorted(set(arr))))
    def hc(a,c):
        return h(a+c)-h(c)
    def mi(a,b,c=()):
        return hc(a,c)-hc(a,c+b)
    for order in permutations(range(3)):
        xa=xb=()
        pred=pair=broken=0
        for i in order:
            ai=(A[i],)
            bi=(B[i],)
            C=R+xa+xb
            pred+=mi(ai,C,T)+mi(bi,C,T)
            pair+=mi(ai,bi,C)
            broken+=mi(ai,R+xa,T)+mi(bi,R+xb,T)
            xa+=ai
            xb+=bi
        target=sum(hc((i,),T) for i in A+B)-hc(A+B,R)
        assert pair<=mi(A,B,R)+1e-11
        assert abs(pred+pair-target)<1e-11
        assert abs(target-(sum(hc((i,),T) for i in A+B)-h(A)-h(B)
                           +mi(A,R)+mi(B,R)+mi(A,B,R)))<1e-11
        failures+=abs(broken+pair-target)>1e-6
        checks+=1
assert failures>0
for p in range(4,66,2):
    theta=Q(1,2)-Q(1,p)
    power=4/(2*theta)
    assert power*(1-Q(2,p))==4
    assert power>4
# Normalization factor: m layers at spacing s' in a large cube.
for s in (32,64,192):
    for n in range(2,28,2):
        L=n*s
        for done in range(4):
            markers=n**4//(2**done)
            assert Q(n*L**3,markers)==2**done*s**3
print("exact-weight entropy chains",checks,"wrong-history controls",failures)
print("moment exponents",31,"layer normalizations",156)
```

## Linked article and lower-limit strengthening

Stack+ packet **71130416801c396b8270fa977153ce6ba84de2e7768bc81065c8dd02de63ea9c** verified against thermal-separation.tex SHA-256 **9c7d341f947e5318badc3756a5f8ee914994c23b867b26826682193a383fca69**. Sections 4, 5 and 7 and the lower-limit passage in the preceding slab proposition pass.

The left side of the finite tiling inequality divided by the number of regular cubes is a single fixed-law total correlation at fixed L and t. Since the comparator entropy is controlled by an iterated upper limit along the whole extraction, at fixed outer period it remains bounded along a subsequence approaching the inner lower limit of the thermal term, with the original period-dependent upper bound. Choosing the periods approaching the outer lower limit then costs at most the original iterated upper bound. Each later doubling step uses a deterministic inequality about the same selected law. The minimizing subsequences need not be the same at different times, and there is no interchange of an infinite sum and a regulator limit.

The step from the sparse past to the full exterior tail uses the full selected-cube information bound in the correct direction. The factor 16 in the per-marker increment follows from the four doubled side-length bounds. The two-list estimate retains its exact identity and the shifted support offsets keep the required five-time-unit multiples between every observation layer and the adjacent conditioning strip. The approximation by finite-valued tests is after the cube limit with no coefficient depending on alphabet size.

For the pointwise consequence under the separate power envelope, the crossing scale U=(C/φ(t)) raised to the power 1/(3+ξ) is at least t. The monotone part of the geometric sum costs a constant times U³φ(t), the remaining part a constant times CU to the power −ξ. Their common scale is φ(t) raised to ξ/(3+ξ). Inverting with the stated smaller exponent loss yields exactly the displayed lower power. A zero value of φ(t) forces all subsequent dyadic terms zero, excluded in the gapless branch.

For the finite-torus identity the largest transfer eigenvalue cancels before taking any lower limit. The correction term at period P is multiplied by t/P and its iterated upper limit vanishes under the stated finite upper bound. Individual-side monotonicity of the volume-normalized log partition function is the monotonicity of positive Schatten sequence norms after holding all other sides, the spacing and the bare coupling fixed. The equal-side pressure sufficient condition gains exactly one factor t. No independent retuning or uniform control of infinite dyadic tails is implicit.
