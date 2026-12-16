# Sharp two-reflection obstruction

I verified Stack+ packet e53ad36d28ca3cf202fbf45f03ad830db0c556022f79602be04536c443a8f3b2 in work/wilson-resume and read cone-tail.tex SHA-256 0fb0f6215ca7c6800c2fdf55884de0eff4a92a3db0f2c0d4e255fb38ad922e71. Sections 1–2 pass as written.

The time average has multiplier between zero and one and $E h(E)\le2$ by direct integration. Positivity of the spatial Hankel matrices survives the limit by ordinary Riemann sums. Their diagonal entries are nonnegative, and the two-point determinant gives the midpoint inequality. Continuity hence gives convexity through the endpoint. The finite spectral measure and the support condition dominate the difference quotients, proving concentration at zero momentum in the linear case. The dyadic argument uses an integrable upper bound because $h(E)w(|p|)\le2/c$. The split into $j\le n$ and $j>n$ has exactly the required factors.

For the converse, discard the vanishing coefficients before counting poles. The tail sum of the nonnegative coefficients gives the lower bound even if some of the dyadic weights are equal. The upper bound follows by geometric summation for the earlier terms. The Fourier density integrated over frequency is $\pi\sqrt{g(z)}/z$. Its integral on a spatial shell is comparable to $1/L_n$ using at most one index change. For a nonempty finite sum, each active summand is strictly increasing between poles and the pole residues of $g$ are negative. The zeros of $g+\omega^2$ exhaust the numerator degree. The complete fraction has no pole at any previous pole of $g$, and its residues at the new poles are positive. At zero frequency it is exactly $1/z$. The exponential transform in the spatial variable thus gives rank-one positive matrices at each frequency and pole. Passage from finite sums uses ordinary monotone convergence of the densities. The example concerns two reflection directions and does not contradict the physical spectrum condition.

I supplied the following strengthening to the author. No doubling assumption is needed for nondecreasing positive $L_n$. For divergence let $m=D''$ in the distribution sense on $(0,\infty)$. A bounded nonconstant convex $D$ is nonincreasing with limiting right derivative zero. Integrate the derivative twice, using monotone convergence at zero, to get
\[
  D(x)=D(\infty)+\int_{(0,\infty)} (u-|x|)_+\,dm(u).
\]
Here $\int u\,dm(u)=D(0)-D(\infty)<\infty$. Each tent has Fourier measure $(1-\cos(pu))\,dp/(\pi p^2)$ with this convention. Uniqueness of the finite Fourier measure identifies the sum of these positive measures plus the possible atom at zero. Restrict to a compact interval $[a,b]\subset(0,\infty)$ of strictly positive $m$-mass. For $q=2^n$, $\int_q^{2q}(1-\cos(pu))\,dp\ge q-2/a$, uniformly on that interval. Thus each sufficiently large shell costs at least a positive constant times $1/L_n$ in the weighted integral, contradicting its finiteness. For convergence put $\widetilde L_n=\min_{0\le k\le n} (3/2)^{n-k} L_k$. This is a nondecreasing minorant with successive ratios at most $3/2$. Its reciprocal sum is at most three times the original reciprocal sum by geometric convolution. The construction for $\widetilde L$ therefore meets the original lower support bound.

The exact checks below give 240 interlacing patterns, an invalid signed coefficient control and 99 minorant examples. This review contributes the growth-assumption removal and therefore does not replace a separate check of that strengthening.


```python
"""Exact rational controls for dual reflection via Stieltjes fractions."""
from fractions import Fraction as F
from itertools import product
from math import prod

tests=0
for weights in product([0,1,3],repeat=4):
    a=[4**i for i,v in enumerate(weights) if v]
    w=[weights[i] for i,v in enumerate(weights) if v]
    if not a:
        continue
    for c in (F(1,3), F(2), F(8,7)):
        # Numerator of g+c after clearing its distinct active denominators.
        def P(z):
            return c*prod(z+b for b in a)+sum(
                u*t*z*prod(z+b for b in a if b!=t) for u,t in zip(w,a))
        assert P(0)>0
        for i,b in enumerate(a):
            assert (-1)**(i+1)*P(-b)>0
        tests+=1
# A negative coefficient invalidates the increasing interlacing proof.
assert F(1,2)*(1+1)-1==0  # A new positive pole at z=1.

for j in range(1,100):
    # Doubling by 3/2 corresponds to an allowed exponent strictly below 1.
    L=[2**(i*i//j) for i in range(20)]
    M=[min(F(3,2)**(i-k)*L[k] for k in range(i+1)) for i in range(len(L))]
    assert all(x<=y for x,y in zip(M,L))
    assert all(x<=y<=F(3,2)*x for x,y in zip(M,M[1:]))
    assert sum(1/x for x in M)<=3*sum(F(1,x) for x in L)
print(tests,'interlacing tests, 99 growth minorants')

```

## Linked verification

I verified packet 213b99a4b3b3d491e44af67bbc458f19f82ed1e4eec9a0aed54c3672b3681a82 with cone-tail.tex SHA-256 2a4e2b69f4c874a582dee858c9aea9ba488eacbd1bb1f32a6aea0d6d3801a653. The new Section 2 carries the strengthening correctly. The right derivative at $u>0$ gives the mass of the open tail interval, including derivative jumps via the indicated convention. The Fourier normalization is $1/\pi$, and integration over the positive dyadic shell with $2^n\ge4/a$ yields the lower factor $1/(4\pi L_n)$ as stated. The ratio $3/2$ in the minorant gives the convergent geometric factor $9/16$ in the upper bound for the rational construction. The strict interlacing and Fourier checks above remain applicable. The growth-assumption removal is my contribution, so this follow-up confirms implementation only.
