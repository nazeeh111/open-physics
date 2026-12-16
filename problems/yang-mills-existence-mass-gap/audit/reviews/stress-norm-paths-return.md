# Review of stress-norm, Sections 2–3

**Verdict.** No substantive defect identified in the spectral and energy-path estimates under the assumptions in the frozen paper. The low-energy matrix-norm comparison is an additional hypothesis. The energy paths by themselves do not establish it.

I extracted the artifact of Stack+ packet `d0355b8e31af44390dd33c0e314f99de2cd2b405d73e65d6b62ba5f69d31439b` under `work/scale-anomaly` and checked the digest `7c5af8127fa69546444c3e40b8562b18436263bd9c279e222462a253d2064788`. The assigned focus is the analytic implication in Sections 2–3 and the costs used in Section 4. I did not assume the low-energy norm condition when checking the path bound.

## Reconstructed result

The assumptions are a fixed nontrivial Poincaré vacuum representation, local stress charges acting on the word domain, consistent bounded heat insertions of the 00 component with polynomial cost near short time, and matching of their ordered vacuum products to the real-time continuation. The desired estimate controls a positive vacuum heat moment by a supremum of products of the vacuum cutoff norm and the compressed operator norm. For one commutator the compression can be restricted to the single radial vacuum column and its bounded spectral multiples. For repeated commutators the stated proof uses the whole rotation-invariant sector. Flatness is used subsequently to infer a contradiction or a lower bound on the decay exponent.

## Energy forms and spectral input

- Lines 129–164, 304–357. The padding law makes the bounded-energy form independent of the chosen buffer. Taking h=(1+a+b)⁻¹ bounds both inverse heat factors together by e. Strong integration of the doubly truncated form is sufficient since its translates are uniformly bounded. On unit bands the two residual generators have norm at most one after extracting the scalar phase. Thus integration by parts gives arbitrary powers of energy-index decrease. The inequality `(1+i+j)≤2(1+j)(1+|i−j|)` gives the advertised continuity on vectors in every energy-power domain by convolution. A slightly larger integer input exponent handles nonintegral b₀.
- Positive intermediate heat widths first give absolutely convergent point-product sums for each finite length by the polynomial estimate and damping of every internal index. The ordered continued functions then agree by the heat-insertion assumptions. On spacetime smears the arbitrary powers of decay in each energy jump dominate a fixed finite product of polynomial energy factors, since the ends are vacuum indices. Dominated convergence as the added heat tends to zero is justified. The independent justification via original Wightman commutators is needed only for vacuum products of A smears in the expansion. No unbounded operator equality between unrelated domains is invoked.
- Lines 362–430. Radial integration of the shell gives `|p| dE/(4π²)`. The scalar and traceless 00 projectors give `|p|⁴/(3s²)` and twice that, so the kernel is `E⁵(1−s/E²)^(5/2)/(12π²s²)`. Null polarizations surviving conservation are parallel to pp, giving a constant times E⁵. Approximate spacetime identities converge uniformly on each bounded joint spectrum and are bounded by one. Centering removes the vacuum. Since the shell weight is positive strictly above any contributing rest mass, the point law is nonzero by the cited half-space threshold comparison. The monotone w gives nonnegative covariance against E^j in the gamma shape-six probability measure, yielding exactly the factorial factor. In particular the lower bound on U′ is 3/t. The edge limit follows by the two Laplace bounds with any fixed positive time for the high-energy tail. In the flatness equivalence the split at t^(−1/2) gives a rapidly vanishing high part even with a polynomially growing spectral measure. The reverse implication uses V(λ)≤eF(1/λ).

## Filters and repeated commutators

- Lines 442–470. At dyadic level k the 2^k scaled copies contribute constant total support length and variance of order 2^(−k); hence the derivative of the characteristic function is uniformly bounded. The single factor with argument between one and two supplies exponential decay on the interval 1≤|u|≤t. Beyond t the final factor supplies the displayed exponent proportional to t. A sufficiently large fixed number of product copies pays for a single derivative. Rescaling the resulting probability density by t gives radius O(t log t), preserving smoothness and positivity.
- Lines 472–502. Every time derivative of the initial compact test has the same containing support, so the same fixed plateau implements all nested commutators. No repeated enlargement of the support is needed. The sign of the charge gives H^j on the vacuum. The identity is used before removing the spatial approximate identity, and the heat moment limit is taken separately at each fixed t and j.
- Lines 504–554. In the compression with vacuum included, the vacuum row and column have norm at most V(λ) because time and spatial translations preserve energy. On two intervals the scaled difference frequency lies within one of i−k. A fixed smooth cutoff displaced by i−k is legitimate by first approximating both spectral resolutions by finite sums. The L¹ kernel bound follows from the symbol H¹ norm and is uniform because displacing an argument by at most two costs at most `(1+2/t)^(12t)≤e^24`. This proves the claimed slightly weakened exponent 8t without a scalar total-variation claim for the two spectral variables. Compression projections commute with time evolution. Spatial translations need not preserve the radial subspace since the initial matrix bound uses the supremum over all positions. Replacing V by the exact fixed-band norm zᵢ on a vacuum endpoint also works.
- Lines 556–642. The exterior factors give V twice even when the last edge is a filtered one. For j=1 the middle insertion is between vectors produced by radial averages of A or Q applied to the vacuum, followed by functions of H. Their spectral multipliers depend only on energy and spatial momentum length, so at finite energy they are in K. There is no assumed K invariance under all charge products. For j>1 all intermediate vectors are rotation-invariant, with the vacuum allowed. For a path with one deleted edge each vertex is connected by filtered edges to either the initial index or the terminal zero. This proves the maximum bound. For J≤t each product factor pays at least four times its jump in the negative log. For arbitrary J, `exp(−2i₀)≤(1+i₀/t)^(−2t)`, and the product inequality gives the global decay. A second deletion would invalidate this argument.
- At low cutoff the count is bounded by (1+t)^(j+1) and the binomial sum by 2^j. The factor L^(3j) is absorbed in `exp(C j log t)`. For high J the path count and all fixed polynomial growth exponents are bounded by `exp(C j log t)(1+J/t)^(C′(j+2))`. The sum starts at J≥λ₀t/2. With j≤t/(log t)^4 both the exponent correction and j log t are o(t), uniformly. The decreasing-integral comparison leaves exponential decay at a constant depending on λ₀. This analysis is independent of the initial smear width and justifies removing it after estimation.
- Section 4 uses `s_t(2+jγθ)=2t`, so the exterior and compressed estimates fit the heat exactly. At m=0 the positive lower bound on I_j is at least `exp(−2U(t)−O(j log t))`, uniformly subexponential on the admitted range of orders. The high-energy error is thus absorbable. For the power-only comparison the two weighted sums after putting yᵢ=e⁻ⁱzᵢ are bounded by the convolution with e^(−3|i−k|) and the rank-one kernel e^(−i−3k), respectively. This latter argument does not silently discard a band-counting factor.

## Diagnostics

The following deterministic checks ran successfully. They exhaust 94,766 finite paths and locations of a deleted edge, check the two distinct exponential estimates, and evaluate the gamma bound for step weights and the displacement factor. They do not simulate an interacting vacuum.

```python
from itertools import product
from math import exp,log1p,factorial
npaths=0
for j in range(1,5):
    for inds in product(range(7),repeat=j+1):
        row=inds+(0,)
        J=max(row)
        for l in range(j+1):
            jumps=[abs(row[k]-row[k+1]) for k in range(j+1) if k!=l]
            assert inds[0]+sum(jumps)>=J
            for t in (2.,5.4,8.):
                loss=2*inds[0]+8*t*sum(log1p(x/t) for x in jumps)
                assert loss+1e-13>=2*t*log1p(J/t)
                if J<=t: assert loss+1e-13>=2*J
            npaths+=1
print(npaths,'path and endpoint checks')
# The bound fails for two deleted edges.
u=[0,7,0]
assert max(u)>u[0]
# Verify the gamma constant
# for step densities w(E)=1[E>=m] using the exact incomplete-gamma sum.
from fractions import Fraction as Q
def tail(k,m):return factorial(k)*sum(Q(m**q,factorial(q)) for q in range(k+1))
for j in range(1,18):
    for m in range(15):
        assert tail(j+5,m)*factorial(5)>=tail(5,m)*factorial(j+5)
        if m==0:assert tail(j+5,m)*factorial(5)==tail(5,m)*factorial(j+5)
print("255 exact gamma checks")
# Verify the logarithmic loss when shifting the cutoff by two index units.
for t in (2.,6.1,25.,1.e3,1.e6):
    for k in range(50):
        assert 8*t*log1p(k/t)-12*t*log1p(max(k-2,0)/t)<=24+1e-13
print("250 shifted window tests")

```
