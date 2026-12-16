# Conditional thermal entropy, Sections 4–8

**Verdict.** Pass on the specified weak-coupling scales. No material defect found. The deterministic convex extension, strip localization and conditional covariance argument preserve the stated dependencies. The bound on the final entropy comparison can be improved by centering the conditional laws at their common reference minimizer. This is a supplementary result below, separate from the pinned assertion. None of these estimates is a positive physical gap at vanishing mesh.

Stack+ packet `0255c673339beb2f2599eefc4ffddced1e6257934c9aa393c956a3fb8ffb8af3` in `work/gap-only` returned the specified SHA-256 `c1ed62911e929f3a6810e5719406ae65b256691a1af6c7c97da0cce111adc5ea`. In this audit the success, internal gauge and cutoff-score estimates of Sections 2–3 are inputs. I checked their use including support, signs and constants. I also reviewed the transfer and period partition deduction of Section 1.

## Arithmetic of the quadratic comparison

- Lines 669–697. A reversed logarithm is the negative adjoint by the inverse background link. Thus a cyclic product contributes the stated forward-prefix transports. Internal plaquettes and plaquettes crossing just one interface have exactly cancelling background product. At a double crossing there are four crossing variables. The existence of an admissible field bounds the background product by O(b) at each coarse corner. By the elementary-cutoff restriction Taylor expansion then gives `|ℓ|≤C(δ+b²)`. Here `b²/δ=C₀²m²δ=o(1)` with fixed C₀ under the specified scale. Nothing requires a uniformly good background at inadmissible labels.
- Lines 708–764. The independent difference and transpose factors on the product box give the discrete Hodge identity including boundary vertices. The one-dimensional normal divergence term has zero extensions at both ends. Its Poincaré bound controls all internal components by m² times the energy, and path tracing in a tangential face costs m in the squared norm. On a plaquette crossing one face, rotate the starting point to the forward crossing if needed. The two forward logarithms then have opposite coefficients with the same frame. Hence the face gradient is bounded in squared norm by O(m) times the energy. The mean projection on each face has cardinality of order m³. This gives the stated m³ crossing cost and m² boundary trace. In the upper bound the averaged face map has norm at most one, independent of cardinality.
- Lines 768–809. Internal quartic errors do not need any spectral gap input. In fact the cubic Taylor remainder after the quadratic subtraction suffices, giving a Hessian of order δ before summing internal link entries. Smooth saturation introduces a derivative of size 1/δ but the first derivative of the remainder is O(δ²). The resulting cost is `C δm²` relative to the reference quadratic form.
- Lines 810–843. The common mode y and the difference mode z must be saturated separately. At z=0 the plaquette holonomy is identity for all y and the linearized curl vanishes, so both the value and the first z derivative of the remainder vanish. Its second z derivative is zero at the origin. Taylor expansion gives the five displayed bounds, using `δ≤Cb`. The saturation costs are `δ²/b, δ, b` for yy, yz, zz. The total costs after squared trace bounds and Cauchy–Schwarz are respectively `δ²m³/b`, `δm²` and `bm`, all O(m²δ).
- Lines 845–874. The coordinates consisting of three transported link logs and the affine curl z are nonsingular. Solving for the fourth uses only the constant offset bₚ and a fixed sum of bounded linear maps. After saturating y and z the chart remainder has size O(b²), first derivative O(b) and second O(1). Thus the logarithm remains O(δ). In the yy Hessian one obtains O(b²+δ)=O(δ). In the zz Hessian the identities cancel, leaving O(b). The y gradient costs δb, the z gradient b². Saturation gives yy, yz, zz bounds `δ, b, b²/δ`. The first three entries sit on boundary rows. The respective summed costs are bounded by `Cδm²,Cbm,Cb²/δ`. The latter two both have the required order.
- Lines 876–924. Composition of the determinant term with the individual internal saturations uses the coordinate gradient bound and the full Hessian bound, so the diagonal correction needs only C/δ, with no factor counting all coordinates. Smooth even Haar density contributes a bounded Hessian. The three relative costs `m²δ, m²/(βδ), m³/β` tend to zero. The observation term is quadratic with Hessian independent of the observed Z. The resulting extension holds on a neighborhood of the support by the strict saturation margins. The full-space lower bound is `α=cβ/m³`. The normalized density ratio equals a constant times the smooth cutoff product, including zero extension. The entropy inequality therefore costs a factor O(m³/β) on the averaged Fisher bound, giving `C V/(m⁴ β b²)≤C V/m⁴`. No conditioning probability is inverted after averaging.

## Strip correction and locality

- Lines 934–964. Each fixed displacement path has at most four crossings, since its coordinate lengths are less than the minimum interval size. For internal contributions use its full length times the sum of squared entries. Crossing contributions use the number of crossings instead of the length in this first step. Translations are bijections on origins for each path position. This proves squared cost `Cm²∥v_i∥²+Cm∥v_c∥²≤Cm⁴ E(v)` including paths with only one or no nonzero steps.
- Lines 965–1026. The sign of the residual is correct. On an exact gradient the path sum is the initial vertex value minus the translated value, and the residual is the translated average of the gradient. Adjacent edge interchanges add at most 4m plaquette terms at fixed translated positions. A fraction O(1/m) of translated edges in a given direction crosses an interface, so the Cauchy–Schwarz bound on that part gains one factor 1/m in squared norm. These estimates are local with bounded overlap. The side constraints admit adjacent-box neighborhoods without wrapping a whole cycle. Constant frames on boxes trivialize the comparison connection. Each actual transport then differs from the flat transport by O(b), independently of m, since only boundedly many crossings occur. The total path and gradient discrepancy is `O(bm²) sqrt(E)`, absorbed by `mb=o(1)`. To compare the single-interface curls take their separate frames with the two crossing terms already subtracted. The mismatch then involves only internal boundary links. Corner mismatches use boundary rows of the crossing faces. The resulting relative squared cost is `C(b²m+b²m²)`. A uniform O(b) error multiplied by all crossing links without this distinction would be insufficient.
- Lines 1028–1103. The partition can be chosen using the two junction functions meeting any time interval, constant on the first and last quarters. The corrected expression has the claimed sign because `D_g φ=φ_x−Ad(g)φ_y`. The correction is zero on all spatial links and also on crossing temporal links. This is why arbitrary frozen spatial entries are preserved. The mean terms are bounded by `Cm^(−3)∥v_c∥²`. Nonconstant plaquettes require an internal temporal step, so the background product is identity there. The error in commuting the partition through a curl is controlled by `m^(−1)∥u∥`, rather than `m^(−1)∥v_c∥`. A reversed incidence still uses the native tail value of the forward link, which differs from the base value by O(1/m). Internal divergences see first differences of φ and second differences of the time cutoff. Internal `D_B φ` is the difference between v_i and u_i. The endpoint terms vanish by the constant quarters. The reverse decomposition inequality follows from bounded overlap for each local energy term, mean squares included.

## Langevin argument and entropy comparison

- Lines 1130–1176. On the space after freezing, the strip matrix Mⱼ is positive by the global lower bound. The minimum-cost identity for R has value `(v,(RR*)^(−1)v)`, so the two decomposition inequalities give the claimed matrix order with the correct direction. The diffusion matrix is constant and positive definite. The Hessian bounds and projection formula yield `K_s=R*V''R` bounded above by Cβ and below by cβ on the fixed range of R*. The kernel of R is independent of time and is killed by every such K. The intertwiner is `J_s R=R U_s`; reversing this multiplication order would fail for a varying Hessian.
- Lines 1178–1227. Hessian terms meet only boundedly many consecutive time strips. The local matrices Mⱼ⁻¹ᐟ² can be dense within their strips without changing this property. The short-time bound is the ordered simplex expansion, and products of fewer than k factors have zero cross block. For example if `Cβs≤k/(4e)`, the series tail is at most `(4/3)4^(−k)` by `l!≥(l/e)^l`. The longer-time bound is needed only on the fixed range. The short-time integral costs an additional k, absorbed by halving the exponential rate. In the gradient identity the adjoint is `U_s*R*`. Both input vectors are in the range of R*, with their original separated strip supports. The two operator norms give exactly m³. Synchronous contraction in the B⁻¹ metric follows by integrating the convexity inequality along the segment and applying matrix comparison. It justifies convergence to the product mean. Gaussian tails and bounded derivatives at fixed parameters justify the semigroup integrations with Lipschitz test approximations.
- Lines 1229–1291. Direct mixed derivatives vanish because a term of the extension cannot meet both slices. Differentiation of the marginal logarithm gives the covariance of the two partial derivatives minus the mean mixed derivative. Each conditional gradient norm is bounded by Cβ and has the required support. The resulting bound `Cβm³ exp(−ct/m)` holds uniformly at fixed labels and observations. The entropy comparison uses an upper bound by the chosen product law followed by data processing. The sign of the Jensen argument is correct: integrating exp(−Δ) against the joint reference density yields `q₁(x)q₂(y)/q(x,y)`. The given minimizer and moment estimates imply the paper's `C V βm⁹ exp(−ct/m)` error without any dependence on a minimum chart mass.
- The square-root density in lines 149–159 is pointwise the nonnegative transfer kernel divided by the square root of its squared Hilbert–Schmidt norm. Applying the operator norm to the two normalized square roots of the marginals gives the required upper bound on the overlap. Jensen gives its lower bound by exp(−I/2). The excess time in the final choice of t costs only two steps. Periodic subdivision changes at most O(ns/β⁴) plaquettes at time period s. The resulting log partition and top eigenvalue errors have the stated orders and are absorbed at the specified thermal scale. The count is a statement per spatial site in lattice units, and a volume-independent physical trace bound does not follow at β of order log(1/a).

## Additional improvement to the pinned proof

The β in the last entropy error can be removed. Use α=cβ/m³ as above and let A* minimize the conditional reference potential. Along every ray from A* the function
`V(A*+rω)−V(A*)−αr²/2` is nondecreasing on r≥0 by the Hessian bound. If q is the number of real coordinates, the reference radial density conditional on the direction is proportional to
`r^(q−1) exp(−αr²/2)` times a nonincreasing function. The elementary covariance inequality for opposite monotonicities bounds its expectation of `exp(αr²/4)` by the Gaussian radial moment `2^(q/2)`. This is uniform in direction. The variational entropy inequality therefore yields
`E_P∥A−A*∥²≤(4/α)(KL(P||Q)+(q/2)log2)`.
One may derive the inequality by Jensen under P after multiplying the exponential by dQ/dP on its support, first with a bounded truncation. The corresponding reference bound follows by using P=Q.

Apply this to the two differences in (cross), subtracting the same A* in each difference and using the sum of squares bound. After the label and observation average their product expectation is O(V m³/β) by the entropy cost already proved. Thus the new final error is `C V m⁶ exp(−ct/m)`. All that is needed is `t≥C m log(2m)` with fixed sufficiently large C, including the lower side constraints and the strip separation requirement. The other arguments under the original spatial and β upper bounds are unchanged. This gives the improved thermal scale r≥Cm log(2m) and `log W(r)/n≤C logβ log(2m)/m³`. The original statement follows a fortiori.

An independent improvement of the label count is possible using continuous equivariant tree weights and discrete non-tree labels. The manuscript author independently obtained that idea. I communicated the construction and counting argument separately. Neither refinement is required for this verdict.

## Independent exact controls

On the open box with 7,920 sites both Hodge expressions equal 3,847,852. The redundant-strip operator identities and banded products pass for six successive noncommuting Hessians. The radial comparison passed 64 finite rearrangement tests. The checks use only standard Python.

```python
from fractions import Fraction as Fr
from itertools import product
from random import Random
from math import log
r=Random(89317)
# Hodge identity in an open four-dimensional rectangle of admissible side lengths
side=(8,9,10,11)
sites=list(product(*(range(w) for w in side)))
def shift(x,i,d=1):
    return x[:i]+(x[i]+d,)+x[i+1:]
def ok(x,i):
    return x[i]+1<side[i]
v={(x,i):r.randint(-7,7) for x in sites for i in range(4) if ok(x,i)}
left=right=0
for x in sites:
    dv=[v.get((x,i),0)-v.get((shift(x,i,-1),i),0) for i in range(4)]
    left+=sum(dv)**2
    right+=sum(z*z for z in dv)
    for i in range(4):
        for j in range(i+1,4):
            if ok(x,i) and ok(x,j):
                a=v[shift(x,i),j]-v[x,j]
                b=v[shift(x,j),i]-v[x,i]
                left+=(a-b)**2
                right+=a*a+b*b
assert left==right
print('Hodge energy',left,'sites',len(sites))
# Exact strip-support test with a redundant banded map and varying Hessians.
def mat(n,m,f): return [[f(i,j) for j in range(m)] for i in range(n)]
def trans(A):return [list(row) for row in zip(*A)]
def mul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in trans(B)] for a in A]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
n=17
R=mat(n,n+1,lambda i,j:2*int(i==j)+int(i+1==j))
B=mul(R,trans(R));U=eye(n+1);J=eye(n)
for k in range(1,7):
    D=mat(n,n,lambda i,j:(10+(3*i+k)%7)*int(i==j)+int(abs(i-j)==1))
    K=mul(trans(R),mul(D,R))
    U=mul(sub(eye(n+1),K),U)
    J=mul(sub(eye(n),mul(B,D)),J)
    assert mul(J,R)==mul(R,U)
    assert all(U[i][j]==0 for i in range(n+1) for j in range(n+1) if abs(i-j)>2*k)
print("Noncommuting strip evolution identities passed.")
# Tilted Gaussian radial comparison test by exact finite rearrangement.
for p in range(64):
    a=[r.randrange(1,500) for j in range(11)]
    decreasing=sorted([r.randrange(1,500) for j in a],reverse=True)
    increasing=sorted([r.randrange(1,500) for j in a])
    weighted=sum(x*y*z for x,y,z in zip(a,decreasing,increasing))
    assert weighted*sum(a)<=sum(x*y for x,y in zip(a,decreasing))*sum(x*y for x,y in zip(a,increasing))
print("64 radial rearrangement comparisons passed.")

```
