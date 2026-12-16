# Posterior chart, convexity and trajectory review

The independently checked Stack+ packet was **2a1be6af7485b8fc61764df2006f5e0c57ca566334f3993c03868842e7e56031**. The source SHA-256 for posterior-information.tex was **1e5d5dc3b74c0e10756e0143787e6ea7f7ba6c5d1f7d87cefab5c695850b55d2**.

**Decision.** Sections 2, 3, 5 and the comparison of trajectory assumptions pass. The main potential gap, simultaneous control of gauge and winding directions after pinning only coarse observations, is closed by the tree constraint together with the gauge derivative of the observation. The hypotheses require the chosen trajectory at the listed periods. The result implies neither a pressure bound at shorter time and the same coupling nor a positive physical spectral threshold.

## Check against the construction

I compared the supplied checkout at commit 319ecd5274241200b27bb5b143a59133fd670ea6, under submissions/openai-20261028/submission/YM.

* Lattice/Scale gives the odd ratios, strictly increasing list of periods divisible by four, and $a_i^{-1}$ as the cumulative product. RG/History uses the matching $\beta(N,p,j+1)$ for each push to level $j$. Both the endpoint and the intermediate bounds $[b_i/2,2b_i]$ follow from Selected and Conv. Period independence applies to the path array. No comparison between the tuned couplings at distinct periods follows.
* Calendar.Fits.logCost has numerator at least $\log 2$ by Stage.columns_ge, giving $L_{i-1}\ge 2^{J_i^2}$. The physical radius of dependence is bounded by a constant times $\sum_{k=i}^{N-1}(1+J_{k+1})a_k+a_N\le C(1+J_i)a_i$ using stepSlow and geometric decay. Thus it occupies $o(L_{i-1})$ steps on grid $i$. OPE/Therm/Request.Offstage gives all the stated logarithmic bounds. R2I/Campaign/Accepted.Funded gives fixed and stoves. The assertions about those data are scoped as assumptions and a source comparison. This review does not establish a full kernel replay of the construction.
* RG/Patch takes the minimum over rooted frames, with axial tests at the center for every order. The second minimization uses a probability vector even though many offsets have zero weight. RG/Block.likelihood uses site probabilities first, then conditionally independent bond probabilities. Its positive noise factor is exactly the probability-Haar-normalized exponential with fixed penalty. A common primitive uniform for each finite choice suffices for comparisons across two inputs, even at discontinuities. Covariance of the averaged density follows from BlockControl. The argument can use the joint density after tree fixing without a pointwise covariance assertion about off-branch random tags.
* Gauge/Colors and Gauge/Curvature give the normalized Lie norm, smooth skew projection and chord bound. RG/PathActions uses a clipped energy with a real downward jump and a selector attached to the row square. Its diagonal metric identity forces $c_2\le1$. The per-anchor estimates hold after the signed average since every anchor is simply permuted in each channel. The two-slot cap is $2H_i^{\theta(J_i)}\le 2H_i^{1/J_i}$. The other three coefficient budgets are bounded by logarithmic powers. The selector radius follows by using the uniform chord bound two, giving $\lambda\log(2/t_*)=O(B)$.
* RG/Activities has masked regular values, nonempty forced inventories and disjoint supports. The factor permit, and both reads restrictions, allow the extra test to be included in the term value. Lattice/Path.Agrees requires both endpoints and Lattice/Support uses full unions of balls with maximum-distance adjacency. RG/Masks.dirBound permits every individual direction of size $t_*$ and any ordered pair of such directions, so division by $t_*$ or $t_*^2$ gives the required bounds. The increments are left increments and the germ is smooth at healthy configurations.

## Chart and rare-event check

For fixed original tree variables, the change to the other links is a product of left and right translations. The gauges at coarse sites are identity, so the remaining joint density is independent of the original tree variables. Every background fine face either traverses a coarse face or cancels pairwise. The additional local flattening is constant within each block and rotates all tangent components orthogonally. It need only preserve estimates in a local ball. It need not send the entire coordinate box onto itself.

A rooted frame close to the identity trial is uniformly close in every coordinate, since each path from the root occurs with weight $1/(24n^2)$ and all terms are nonnegative. At the flat field the constrained scalar Hessian is $2(nI-\mathbf1\mathbf1^t)/n^2$ in dimension $n-1$. Its smallest eigenvalue is $2/n^2$. The prediction Hessian at identity is one. All derivatives to order three cost at most a fixed power of $\log b$, so inverse Hessians and the first two implicit derivatives have the required bounds in a slightly larger chart. For the converse, a small fine curvature suffices to put the original fine links close to identity on the entire lifted patch, including all relevant tree paths. This activates the deterministic regular choices before using any draw bound. The extra center change rotates the link error without changing its chord, which implies the coordinate test with slack.

The dissemination argument uses site reflections at seams on the finest lattice compatible with the level-$i$ embedding. A common offset covering half the prescribed well-separated events exists by averaging. This uses $h_i/L_{i-1}=o(1)$, so no positive fraction of plaquettes is lost at successive projection steps. On a field with a specified bad plaquette, the smaller branch price is still at least $cH^{6/5}/\log b$. Taking all disseminated events costs this price once per cell. The unrestricted error per cell is $L^4H^{o(1)}=o(H)$, including the small-ball Haar logarithm. The mask bounds and the induction at the first uncovered flag control the remaining factors. Thinning and the one- or two-sample union bounds therefore leave the asserted stretched exponential in $H$.

## Coercivity and weighted covariance

The range after truncation is $O(r_0)$. A retained additive term meeting a free variable reads only regular fields since $r_0/\rho=b^{-6}$. Thus neither the jump in clipping nor a selector boundary is differentiated. A row square has a positive first-derivative square plus a residual with at least one undifferentiated small row. The cubic and quartic terms likewise retain a small slot. Counting all anchors and second links adds only a fixed polynomial in route length, paid by the exponential path width. After multiplication by $\beta$, the residual is $b^{1/2+o(1)}$ in absolute row sums. The regular remainder contributes at most $C(1+B)^Cb^{-11/10}t_*^{-2}$. The direct quadratic and final noise terms retain a common lower coefficient $c b/\log b$.

At flat field, the sum of a linear variation over the two tree paths and an arbitrary intervening free edge equals the variation on that edge. Internal paths close. For a crossing edge they join the two coarse centers. Subtracting a local gradient obtained by coordinate integration leaves an error bounded by local curl times a polynomial in patch length. On that gradient the prediction is exactly the difference of the vertex values at the two centers, by differentiating the unrestricted gauge transformation. This identity remains applicable when the original variation vanishes on arbitrary further frozen links. Local rotations and derivative comparison give the same estimate on the free cube with an extra $O((1+\log b)^C u)$ times the local maximum variation. Squaring and summing uses only polylogarithmic overlap, so the extra term is absorbed. The result gives $b(\log b)^{-C}$ before subtracting the residual, yielding the stated $b^{1/2}$ lower bound for large $b$.

For the Neumann comparison the reduction to the ordinary Laplacian gives an $L^2$ right side. Tensor cosine expansions converge in $H^2$ because the sum of the squared mixed-derivative multipliers is bounded by the squared Laplace multiplier. The two boundary cancellations hold separately on faces normal and tangent to the differentiating coordinate. No third derivative of the weak solution is required after passage to the limit. The conjugated Hessian perturbation costs at most $b^2(e^{C b^{-2}}-1)=O(1)$ by the range and absolute row and column bounds. This proves the comparison on the product of intervals. The normalized four-corner potentials have no term meeting both changed regions. Interpolation preserves the Hessian bounds and integration of the mixed derivative leaves a polynomial times $e^{-2b^4}$, adequate for the asserted exponential estimate.

## Discriminating controls

The script below uses only the standard Python library. In the full $L=3,J=4,R=21$ patch, a field constant in two coordinates reduces all 24 orders exactly to two orders with equal multiplicity. Write $\bar S_x$ for the average of the linear path sum from $x$ to a uniformly chosen endpoint over all orders. Reversal makes the matrix of these ordered averages antisymmetric. The rooted score equation has solution $h'_x=\bar S_0-\bar S_x$. The script explicitly sums the paths and computes the predictor differential using the projected four-roll weights. The crossing gradient yields $(-1,-2)$. A harmonic crossing-only field with zero curl and zero tree variations gives $(1,0)$, a null direction if the prediction penalty is omitted. A non-flat field gives $(35192/27,70384/27)$. Three unequal weights also test the Neumann identity by exact polynomial moments for the density $7-x^2-y^2+xy$ on $[-1,1]^2$. Each mixed contribution is nonzero. These calculations check signs and normalizations. The proof covers the arbitrary dimensions and free subsets.

```python
"""Independent arithmetic controls of two conditional-action identities."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

# Axially separable four-dimensional fields, one fixed Lie direction.
L, J, P = 3, 4, 60
R = (J + 3) * L
assert R == 21 and P % (4 * L) == 0
roll = Counter(map(sum, product((-1, 0, 1), repeat=J)))
N = (2 * R + 1) ** 2
assert sum(roll.values()) == L ** J

def frame_control(kind, direction):
    # Loops and all 24 coordinate permutations reduce exactly to two
    # segment orders on the two varying axes with multiplicity 12 each.
    e = tuple(int(direction == i) for i in range(2))
    b = tuple(L * v for v in e)
    def potential(x):
        if kind == "gradient":
            a, c = (((v + 1)//L) % (P//L) for v in x)
            return a*a + 2*c - a*c
        return 0
    def edge(x, i):
        y = list(x)
        y[i] += 1
        if kind == "gradient":
            return potential(x) - potential(y)
        if kind == "harmonic":
            return int(i == 0 and x[0] % L == 1)
        if kind == "curl":
            return int(x[i] % L == 1)*(i + 1)*(x[1-i] % P)**2
        raise ValueError(kind)
    @lru_cache(None)
    def primitive(i, a, c):
        if not a:
            return 0
        u = a - 1 if a > 0 else a
        sign = 1 if a > 0 else -1
        return (primitive(i, a - sign, c)
                + sign*edge((u,c) if i == 0 else (c,u), i))
    def segment(i, a, b, c):
        return primitive(i, b, c) - primitive(i, a, c)
    def routes(x, y):
        return (segment(0,x[0],y[0],x[1]) + segment(1,x[1],y[1],y[0])
                + segment(1,x[1],y[1],x[0]) + segment(0,x[0],y[0],y[1]))
    def add(x,y):
        return x[0]+y[0], x[1]+y[1]
    origin = (0,0)
    def patch(c):
        points = list(product(*(range(t-R,t+R+1) for t in c)))
        def avg(x):
            return sum(routes(x,y) for y in points)
        base = avg(c)
        vals = {}
        for t in product(roll, repeat=2):
            x = add(c,t)
            # Scaled by 2N. The score gradient sums all ordered pairs.
            resid = avg(x)
            vals[t] = base - resid
            assert vals[t] + resid == base
            if kind == "gradient":
                assert vals[t] == 2*N*(potential(c)-potential(x))
            elif kind == "harmonic":
                assert vals[t] == 2*N*((t[0]+1)//L)
        assert vals[origin] == 0
        return vals
    a1, a2 = patch(origin), patch(b)
    out = 0
    for t in a1:
        walk = segment(direction,t[direction],t[direction]+L,t[1-direction])
        out += roll[t[0]]*roll[t[1]]*(a1[t] + 2*N*walk - a2[t])
    out = F(out,2*N*L**(2*J))
    if kind == "gradient":
        assert out == potential(origin) - potential(b) != 0
    if kind == "harmonic":
        assert out == 1 - direction
    if kind == "curl":
        assert out != 0
    return out

# Tiny integer polynomial ring. Tests the weighted Neumann identity
# with genuinely coupled potential and a non-product test polynomial.
class Poly(dict):
    def __add__(p,q):
        out = Poly(p)
        for k,a in q.items():
            out[k] = out.get(k,0)+a
        return out
    def __mul__(p,q):
        out=Poly()
        for (i,j),a in p.items():
            for (k,l),b in q.items():
                x=(i+k,j+l)
                out[x]=out.get(x,0)+a*b
        return out
    def __rmul__(p,n):
        return Poly({k:n*a for k,a in p.items()})
    def d(p,i):
        return Poly({(k-(i==0),l-(i==1)):a*(k,l)[i]
                     for (k,l),a in p.items() if (k,l)[i]})
    def integral(p):
        return sum(F(4*a,(k+1)*(l+1)) for (k,l),a in p.items()
                   if k%2 == l%2 == 0)


def box():
    one,x,y = (Poly({z:1}) for z in ((0,0),(1,0),(0,1)))
    r = 7*one + (-1)*x*x + (-1)*y*y + x*y
    a, b = one + (-1)*x*x, one + (-1)*y*y
    h = a*a*b*b*(one + 3*x + x*y)
    v = r*r*h
    # v_i = r u_i, hence L_i v = -v_ii - r_i u_i.
    u = [2*r.d(i)*h + r*h.d(i) for i in range(2)]
    g = [v.d(i).d(i) + r.d(i)*u[i] for i in range(2)]
    for w in ((1,4),(25,1),(4,9)):
        lhs=rhs=mixed=F(0)
        for i,j in product(range(2),repeat=2):
            lhs += w[i]*(r*g[i]*g[j]).integral()
            a = v.d(i).d(j)
            rhs += w[i]*(r*a*a).integral()
            k = r.d(i)*r.d(j) + (-1)*r*r.d(i).d(j)
            t = w[i]*(r*k*u[i]*u[j]).integral()
            rhs += t
            if i != j:
                mixed += t
        assert lhs == rhs > 0 and mixed != 0
    return "three weighted identities, nonzero mixed terms"


if __name__ == "__main__":
    for kind in ("gradient","harmonic","curl"):
        print(kind,*(frame_control(kind,i) for i in range(2)))
    print(box())
```
