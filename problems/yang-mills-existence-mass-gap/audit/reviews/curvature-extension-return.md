# Independent review of curvature cancellation and the entropy bound

I verified the Stack+ packet **5a4c5461d976e0adf0104f048ff41e36c3dd3f7dbf3eab06f5147224b947c0c4** at the stated project. The manuscript at review had SHA-256 062de4e4a73911c7619d4c6a4fc986287de7132717ba874091318aa164191871.

**Decision.** Sections 6–9 pass for the conditional estimates and scales in the manuscript, taking the preceding chart, cutoff average and Fisher estimates as inputs. I checked the companion stable decomposition in *A mesoscopic entropy bound for Wilson transfers*, Sections 6 and 7, against the altered radii and dependence regions. The conclusion bounds the logarithm of a thermal trace per spatial vertex at specified lattice times. Allowing arbitrarily many levels here is consistent with these estimates.

## Cancellation and Hessians

* Lines 973–1038. The free-box incidence identity cancels all mixed terms by moving one difference in a separate coordinate. Longitudinal adjoint differences give a one-dimensional zero-boundary energy extending one step beyond each end, hence norm loss $m$. Applying the ordinary path trace gives $\sqrt m$ on internal boundaries. The tangential difference of crossing variables is controlled by the corresponding curl and the two internal boundary values. Face Poincaré therefore has loss $m^{3/2}$ including the control of the mean by its squared term. The end row trace gives $m$. In the codimension-two estimate the two transverse axes of each internal entry are perpendicular to the entry's own direction. Product cosine modes have maximum $O(1/m)$ in these two axes and inverse eigenvalues $O(m^2/|k|^2)$. Thus the cross sum gives $O(\log(2m))$ at the level of squares, independent of the other two coordinates. The internal norm factor $m$ cancels against $m^{-1}$ in the constant mode. Square summation is over distinct or boundedly repeated rows.
* Lines 1042–1073. Subtract one product-array mean on each parent set. The child average differences have zero sum over that set with counting measure, so unequal child sizes create no error. The shortest active side is comparable to the longest by simultaneous halving and the initial aspect bound. On long thin terminal parents, the longest side is then bounded. For the $\ell^1$ Poincaré step join two points by coordinate paths. The aggregate multiplicity of an edge, after division by the parent volume, is at most the corresponding side length. The two costs using $e_0$ and $\delta/k_R$ apply to the same deviation. Taking the smaller of the two deviation bounds separately in the two terms is legitimate. The sum over generations costs $O(L)$. The discrete derivative of a product uses two endpoint values and the degree is uniformly bounded.
* Lines 1077–1162. The set for the extension is convex and compact in Lie logarithm coordinates. The matrices transporting the variations and the constant Taylor bilinears use only the group centers and the chosen ordering. For inner faces the extra boundary terms in summation by parts are of size $O(m\delta E)$ since shifting the stencil by one uses the same trace bound by differencing once. At a corner $|Z' - L_p v|\le Cb|v_p|$. The $O(b)$ Hessian error times $\delta$, and the replacement of $Z$ by $\ell$ at quadratic cost $b^2$, are both covered by $C b^2 |v_p|^2$. The trace estimate turns this and the first-derivative error into $C(bm+b^2m^2)E$. The signed part uses the codimension-two improvement and costs $C L(e_0m^2+\delta m\sqrt L)E$.
* Lines 1164–1227. In a single-interface plaquette the two crossing factors occur as exponentials of the forward variable and minus the other forward variable in a common frame. At zero internal entries and zero difference their product is identically one, independent of the common mean. Hence the first and second pure mean derivatives cost $O(\delta)$. The error in the first derivative is bounded in norm by $C(\delta m^{3/2}+b\sqrt m)\sqrt E$. The three quadratic error terms on line 1204 follow from the norm losses $m^{3/2}$ and $m^{1/2}$ on the two variation arrays. Replacing the crossing difference by the curl and two internal entries is essential. The internal entry then has difference bound $C\sqrt E$ on the indexing rectangle. For the curl portion direct Cauchy–Schwarz suffices. With $m^{3/2}\delta\le L^{-3}$ and $b=\sqrt m\delta$, all the displayed errors tend uniformly to zero, in particular $L e_0 m^2=L m^3\delta^2+L^2 m\delta$ and $L\delta m^{3/2}$.

## Extension and propagation

* Lines 1236–1285. After changing coordinates, the segment bounds on $F=f+\epsilon |x|^2$ give gap at least $\epsilon |x-y|^2/2$ and gradient difference at most $3\epsilon |x-y|$. Minimizing over $z-x$ gives precisely the $1/(18\epsilon)$ correction. Every affine support lies below the infimum of tangent quadratics and therefore below its convex envelope. Translating all terms of an approximating convex combination by the same displacement shows the upper second difference bound is preserved, independently of dimension. Convolution then gives the stated Hessian bound. The quadratic sandwich on the entire space, at every point of $K$, gives uniform first derivative accuracy after smoothing even for a lower-dimensional $K$. Only this last accuracy has a dimension-dependent choice of smoothing radius.
* Lines 1287–1337. Every local term in the quadratic form occurs with bounded multiplicity because there are boundedly many adjacent boxes. Thus the extension remains within $o(\beta)\mathcal E$ globally. The $O(1)$ determinant and Haar Hessians in ordinary norm are absorbed via $m^3/\beta\le L^{-18}$. Neither the nonlinear extensions nor their bounds need depend on the Gaussian observations. At fixed finite size all smoothing errors can be made exponentially small simultaneously within the relevant label lists. The score in the entropy bound is the gradient of the log cutoff plus that error. The logarithmic Sobolev constant costs $m^3/\beta$ for squared gradients. This cancels $1/m^3$ in the score and leaves $1/(\beta b^2)=1/(m L^{12})\le1$. Smooth squares and compact support allow the regularization at vanishing density.
* Lines 1356–1411. The sum of absolute values on the prescribed paths has norm at most $Cm\|v_{\rm i}\|_2+C\sqrt m\|v_{\rm c}\|_2$. Crossings are bounded in number on each fixed path. Local frames on a finite grid of boxes give a flat connection at distance $O(b)$ because each coarse interchange costs $O(b)$. The resulting error in the averaged potential or in its edge difference costs $Cb m^2\sqrt{\mathcal E}$. For the curls the orientation choice at a single interface leaves both crossing terms unchanged in their common frame. This saves the factor otherwise lost from estimating bulk crossing entries without their boundary restrictions. The total curl error costs $Cb(\sqrt m+m)\sqrt{\mathcal E}$. Thus $mb\le L^{-3}$ suffices here. Rechecking the companion partition and the temporal correction, the frozen links remain zero. At active cutoff changes the time step is internal and the local background holonomy equals one. Mean terms cost $Cm^{-3}\|v_{\rm c}\|^2$ in aggregate. Differentiating a second time in the divergence part yields the factor $m^{-2}$ against the potential before squaring. These are exactly the bounds available from the modified homotopy.
* Lines 1413–1453. Minimizing $\sum_j\|w_j\|^2$ at fixed $Rw=v$ gives the form $(v,(RR^*)^{-1}v)$. The two strip decomposition bounds therefore give the correct order $RR^*\asymp M^{-1}$. The lifted Hessian acts on a fixed range with no kernel there and its complement stays invariant. Exponentially decaying long-time estimates apply on that range. The ordered short-time products have no entries between supports separated by more than their bandwidth times the number of factors, even for noncommuting time-dependent matrices. The whole-region extensions introduce at most two successive time intervals. This preserves the separation at order $t/m$. Gradient pairings cost $Cm^3/\beta$ times the decay in lattice steps. Each partial derivative of the potential has gradient at most $C\beta$ supported within four box lengths in lattice units as stated. Differentiation of the marginal logarithm has a covariance term and a mean mixed derivative term, the latter exactly zero by separation. The final prefactor is $C\beta m^3$.
* Lines 1455–1521. At the minimizer the strong-convexity comparison gives a decreasing radial density ratio to the indicated Gaussian, including after conditioning on directions. The exponential moment of the comparison Gaussian is $2^{k/2}$, giving line 1461 by entropy. Jensen's inequality uses the reciprocal ratio and has the stated direction. Both differences can be centered at the same minimizer, which removes all shifts depending on observations. The product of the mixed Hessian bound with the second-moment estimate gives the factor $m^6$ and no residual $\beta$. Taking $C'$ large forces $m^6e^{-ct/m}\le C m^{-4}$. The square-root kernel compression has Hellinger affinity at most $W(t)^{-1/2}$, so the lower relative entropy bound on affinity gives $\log W(t)\le I$. The partition in space leaves each replacement period within the hypothesis for $m$ and costs $O(nt/\beta^3)$ in the partition logarithm. The normalized top eigenvalue comparison follows at fixed spatial size by letting the independent integral time variable tend to infinity. No physical spectral exchange is required.

## Local obstruction and additional checks

The corner counterexample concerns the family within its specified local domain. Paired paths with variation signs $-X,-Y,X,Y$ give second logarithmic derivative $2[X,Y]$. The $m^2$ identical terms therefore add with the same sign, while the four mean terms alone give $2(|X|^2+|Y|^2)$. For an explicit cross-check in $\mathrm{SU}(2)$ use quaternion units $i,j,k$ as $X,Y,Z$ and the real scalar part for the normalized trace. The product is
$\exp(\delta k-si)\exp(-sj)\exp(si)\exp(sj)$.
Its exact second derivative of $1-\operatorname{Re}$ at $s=0$ equals $\cos\delta-\sin(\delta)/\delta+4\sin\delta$. This has leading term $4\delta$ as predicted. At $m=\lfloor\beta^{1/3}L^{-6}\rfloor$, $m^2\delta$ has order $\beta^{1/6}L^{-6}$ and diverges. The tile condition at the root excludes these arrays in that regime. At fixed physical size and logarithmic coupling the trace upper estimate per vertex still gives a potentially divergent total bound. The distinction at lines 1590–1606 matters.

No repair to the theorem is required. One possible optimization is to count the rectangle interchanges in the dyadic chain by their larger edge length. There are $O(1)$ edges per dyadic length $l$, each with $O(\log(2m))$ partners of length at most $l$. The summed cost is at most $C L\log(2m)\sqrt{m/\beta}$ in place of the cruder $C L^3\sqrt{m/\beta}$. This optional observation is separate from verification of the manuscript's stated powers.

I ran the following independent check in Python. All twelve irregular partitions, ninety exact tangent controls and forty quaternion samples and the exact quaternion jet passed.

```python
"""Independent exact controls on cancellation, extension and corner signs."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import cos, sin

rng = Random(0xC0FFEE)


def subboxes(box):
    choices = []
    for u, v in box:
        if v - u == 1:
            choices.append([(u, v)])
        else:
            w = (v + u) // 2
            choices.append([(u, w), (w, v)])
    return product(*choices)


def coords(box):
    return list(product(*(range(u, v) for u, v in box)))


def diffs(box):
    for a in coords(box):
        for i, (_, v) in enumerate(box):
            if a[i] + 1 < v:
                yield a, a[:i] + (a[i] + 1,) + a[i+1:]


def tile(sh):
    box = tuple((0, m) for m in sh)
    sites = coords(box)
    u, v, z = [{a: rng.randrange(-21, 22) for a in sites} for _ in range(3)]
    w = {a: u[a] * v[a] for a in sites}
    def avg(b):
        c = coords(b)
        return F(sum(z[x] for x in c), len(c))
    def detail(parent):
        pp = coords(parent)
        k = max(v-u for u, v in parent)
        w0 = F(sum(w[x] for x in pp), len(pp))
        z0 = avg(parent)
        bnd = sum(abs(w[x] - w0) for x in pp)
        assert bnd <= k * sum(abs(w[x] - w[y]) for x, y in diffs(parent))
        assert bnd <= 2 * sum(abs(w[x]) for x in pp)
        if k == 1:
            return 0
        kids = [(b,avg(b)-z0) for b in subboxes(parent)]
        assert sum(len(coords(b))*d for b,d in kids) == 0
        pv = sum(d * sum(w[x] for x in coords(b)) for b,d in kids)
        assert abs(pv) <= bnd * max(abs(d) for _,d in kids)
        return pv + sum(detail(b) for b,_ in kids)
    return avg(box)*sum(w.values())+detail(box) == sum(z[x]*w[x] for x in sites)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def jet(n):
    # f'' diagonal with norm at most 1, F=f+|x|².
    d = [F(rng.randrange(10,31),10) for _ in range(n)]
    assert all(F(1) <= t <= F(3) for t in d)
    u = [rng.randrange(-33,34) for _ in range(n)]
    grad = [t*w for w,t in zip(u,d)]
    assert dot(u,grad)/2 >= dot(grad,grad)/18
    # z-x minimizing T_x(z)+9|z-x|²/2-T_y(z) when u=x-y.
    a = [-d/9 for d in grad]
    assert dot(u,grad)/2 + dot(a,grad) + 9*dot(a,a)/2 >= 0


def corner():
    # Quaternion algebra in SU(2), X=i, Y=j. Exact pullback along
    # exp(δk−ti) exp(−tj) exp(ti) exp(tj) gives this curvature.
    for k in range(1,41):
        d = 2.0**(-k)
        second = cos(d)-sin(d)/d+4*sin(d)
        assert abs(second/d-4) <= 2*d + 2e-4
    # Exact Taylor jet at 0 of exp(-ti) exp(-tj) exp(ti) exp(tj)
    # to order two: scalar −2 from self terms, +2 from opposed pairs.
    v = [(-1,0),(0,-1),(1,0),(0,1)]
    sc = F(-2)
    xi = 0
    for k, x in enumerate(v):
        for y in v[k+1:]:
            sc -= dot(x,y)
            xi += x[0]*y[1]-x[1]*y[0]
    assert (sc,xi) == (0,2)


if __name__ == "__main__":
    assert all(tile((m,m+3)) and tile((2*m,m+2,m-1)) for m in range(8,14))
    print("12 irregular partitions and exact product-array cancellation pass")
    for _ in range(90):
        jet(rng.randrange(1,48))
    print("90 exact tangent and extension controls pass")
    corner()
    print("40 corner samples and the exact quaternion jet pass")
```
