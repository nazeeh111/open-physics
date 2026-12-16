# Gaussian sign and scope review

The Stack+ packet **767a62e9872d0cf5a59e22d154dadff2cbd1d2478f939fc991c471908d815dc2** verified against the current balanced-shells.tex SHA-256 **acf0cd7be326d62ed1b458b1a0011b0dbe8152b5ba7fa514ac7e84f6ab1daa80** in work/dynamics-resume. I reviewed Sections 1, 5 and 6, including the way Sections 3 and 4 feed the simultaneous sign conclusion.

**Decision.** The initial version passes, conditionally on the stated comparison and localization hypotheses. It is a result about event extraction in one selected law. It does not exclude the events for the actual Wilson law.

## Quantifiers and powers

For fixed $0<\epsilon<1$, $Q_0(1-\beta)=12$ exceeds $16-8\gamma=8+2\epsilon$. The record comparison thus gives $k\ge T^\beta$ before choosing the interval depending on the error tolerance. For any fixed $\lambda>0$ the lower endpoint eventually exceeds $h$, since $\beta-\gamma=\epsilon/8>0$. At each radius distinct centers are separated by $20T$ and all the shell supports fit in the specified box. The “long interval” assertion concerns consecutive integer radii. Link sets at neighboring radii may overlap. Radii separated by at least $d$ do have disjoint supports.

The variance upper bound comes from the single-center diagonal contribution with exponent $-(8+4\epsilon)-8\gamma=-16-2\epsilon$ and the summation of the inverse-square decay over a four-dimensional array. The lower bound on the squared norm per center follows by conditioning the overlap and using that the reference vector X lies entirely outside the largest inner region. The residual estimate divided by the asserted lower threshold has exponent $-\epsilon/2+(8+4\epsilon)/p+o(1)$, strictly below $-2\epsilon/5$ at the chosen p. This pays for the quadratic count of Gram entries. The signs in the physical overlap are consistent with the two mixed Wick factors, and the lower spectral input is the positive-time cone measure of that same component.

## Gaussian estimates

On a good field configuration the covariance of the Gaussian predictor indexed by i and j is $v_{\max(i,j)}$ to relative error $O(\eta_T)$. In the case $\log(v_{a_*}/v_k)\le 1$ all $v_j$ are within a factor e of $v_k$. The terminal regression coefficient lies close to one and its denominator stays positive. Orthogonal projection off the terminal Gaussian contracts the squared norm of every increment by precisely the squared increment of the regression coefficients times the terminal variance. Independence of the Gaussian residual vector from the terminal Gaussian remains valid in the degenerate case.

At the first dyadic stopping depth the interval size is greater than $\eta_T v_k/2$ unless the root already satisfies the stopping rule. This absorbs the additive Gram error up to that level. The remaining connections cost the stated square root times the logarithmic factor in T. If the interval has zero length, the only connections are the final ones, with the same bound. On disagreement the terminal absolute value is at most twice the maximal residual. Its conditional density bound gives the stated sign loss. For log ratio larger than one the bound holds after increasing the numerical constant.

For the balance lemma the PSD contraction applies before restriction to the good configurations. Restriction costs only the reciprocal probability of that event, which tends to one. The denominator of the normalized direction contributes $N T^{-16+4\gamma-o(1)}$. Combining powers gives exactly $T^{-2\epsilon+o(1)}$. The directional derivative bound is dimension-free. Rotation between independent standard Gaussian vectors bounds the fixed centered moments by integration over an interval of length $\pi/2$. With $u=T^{-\epsilon/4}$, division by $u$ leaves exponent $-\epsilon/2+o(1)$. The union over T radii and two smooth functions is harmless. One vector can be fixed after intersecting the large-balance set with the positive-measure small-disagreement set. The good configuration is never queried by the chosen event. Haar averaging at the finitely many endpoints is sufficient for an invariant version as asserted.

The conditional gap test correctly increases $\lambda$ by restricting an existing interval. The vacuum assumptions are used a second time to get finiteness of the upper edge from exhaustion by bounded positive bands. There is no auxiliary-to-physical gap inference.

## Quantitative extension proposed during review

I proposed taking $M=\lfloor(2\epsilon-\zeta)\log_2 T\rfloor$ independent Gaussian vectors and retaining the mean disagreement fraction over bits, for any fixed $0<\zeta<2\epsilon$. This gives joint entropy nearly $M\log 2$ on each shell and information of order $\log T$ between any two shells in the interval. For a sign word use the product of squared smooth upper or lower step functions on the M coordinates with transition width $u=(\log T)^{-2}$. The mean $F$ over the good fields of this product satisfies
\[
  |\partial_D F|\le C\sqrt M\, u^{-1}\sqrt F\,
                 \big(\mathbb E_*\|D W_j\|^2\big)^{1/2}
\]
for each Frobenius-unit matrix D, by splitting off the product of unsquared functions and applying Cauchy–Schwarz. The Lipschitz constant for $\sqrt F$ is therefore $T^{-\epsilon+o(1)}$, using a small regularization at zero if necessary. Its Gaussian second moment is $(1/2+O(u))^M$. Concentration and a union bound over the polynomial number of words and radii yield relative $o(1)$ errors on all conditional probabilities, since $2^{-M/2}$ exceeds the Lipschitz cost by a power. Removing the good-field restriction costs $o(M)$ in the entropy lower bound. The disagreement fraction controls conditional entropy by the sum of the binary entropies followed by concavity. The same reasoning with pth powers is available if the uniform directional pth moment is controlled, as the article author subsequently proposed.

## Arithmetic checks

The script below verifies 20,736 Gaussian regression increments with independent diagonal perturbations and rejects 1,248 covariance arrays having the wrong triangular order. The scale inequalities pass 99 rational exponent tests. The last finite-support example records the limitation of the covariance-only bound. A uniformly random coordinate vector in dimension D has directional second moments at most $1/D$, but any deterministic sign code of it has entropy at most $\log D$. Thus extending the information bound past the corresponding coefficient requires genuinely higher directional control.

```python
"""Exact regression, covariance exponents and small-alphabet control."""
from fractions import Fraction as Q
from itertools import product
from math import floor, log2

regress = fail = 0
# Brownian nested covariances v_{max(i,j)} plus independent noises.
for whole in (2,3,5):
    for steps in product(range(3),repeat=3):
        v=[Q(whole+sum(steps[i:])) for i in range(4)]
        for noise in product((Q(0),Q(1,50)),repeat=4):
            k=3
            def cov(i,j):
                return v[max(i,j)]+(noise[i] if i==j else Q(0))
            c=[cov(i,k)/cov(k,k) for i in range(4)]
            assert min(c)>Q(1,2)
            def res(i,j):
                return cov(i,j)-c[i]*c[j]*cov(k,k)
            for i,j in product(range(4),repeat=2):
                assert res(i,k)==0
                raw=cov(i,i)+cov(j,j)-2*cov(i,j)
                rr=res(i,i)+res(j,j)-2*res(i,j)
                assert 0<=rr<=raw<=abs(v[i]-v[j])+noise[i]+noise[j]
                assert rr==raw-(c[i]-c[j])**2*cov(k,k)
                regress+=1
            # Reversing the triangular order gives a non-PSD two-by-two.
            if v[0]>v[k]:
                assert v[0]*v[k]-v[0]*v[0]<0
                fail+=1
for i in range(1,100):
    e = Q(i,100)
    p = 4*(floor(50/e)+1)
    gam=1-e/4
    n=8+4*e
    root = (-16+4*gam)/2
    op = -4*gam-(n-16+4*gam)
    assert op==-2*e and root==-6-e/2
    ratio = (-n/2+n/p-2*gam) - (root-e/2)
    assert ratio<-2*e/5 and 2+ratio*p/2<0
    assert 96/e*(e/8)>16-8*gam
# A uniform random coordinate vector in dimension D has operator
# second moment 1/D and no deterministic sign code of entropy >log_2 D.
for D in range(2,28):
    assert log2(D)<log2(2*D) and Q(1,D)>0
print("regression controls",regress,"wrong-order determinants",fail)
print("exponent tests",99,"finite-support obstructions",26)
```

## Linked logarithmic information result

Stack+ packet **9df9598c5869ed69d511be074a46e30806446d79e46321cd700273adcd95d509** verified against balanced-shells.tex SHA-256 **6cb98be214fe94ae9648d989880b8c494e278dfb9e95e210cd8982fd0746d0cc**. The revised Sections 1 and 5 and the weighted direction calculation in Section 4 pass. The proof uses a genuinely stronger assumption than a directional second moment alone, as needed in the last control above.

The weighted graph bound sums each leaf with the row square norm and the Euclidean coefficient norm. The symmetrically weighted kernel has squared Hilbert–Schmidt norm at most a fixed constant times the coefficient square sum, since twice the product of absolute coefficients is bounded by their squared sum. The repeated-point contribution uses the triangle inequality before raising the squared sum to the half moment order. Thus the directional moment is uniform even for signed vectors and remains valid after scalar conditional expectation.

The Euclidean Lipschitz estimate for the pth norm of the smoothed product follows by telescoping and summing at most the square root of the word length times the Frobenius displacement. Compared to the Gaussian moment scale at least T to the negative half epsilon, the Lipschitz loss is smaller by a power. With the stated moment order the union exponent is minus one minus half p epsilon, strictly negative. Raising the upper and lower approximants to the pth power keeps the indicator sandwich because the indicators are binary. The full set of word probabilities is controlled simultaneously on the good law. Removing that restriction incurs its failure probability just once in total variation, with no factor for the number of words.

The bound for the shorter interval is valid by the same deterministic record inequality, with its new left endpoint still above the minimal allowed radius. The product of the word length and the inverse three-halves power of log T tends to zero. Both conclusions hold on the same deterministic directions after intersecting the high-probability Gaussian events with the positive-probability mean Hamming condition. Binary entropy controls the conditional word entropy for every pair of radii by the average mismatch bound. The logarithmic coefficient can be increased by choosing the fixed moment order and its accompanying physical hypotheses before the scale limit.

Private credit. Coherent Wilson suggested the Gaussian word amplification and normalized Hamming criterion. Block dynamics obtained the higher directional moment via weighted graphs, the strengthened pth-norm argument and the short full-agreement interval.
