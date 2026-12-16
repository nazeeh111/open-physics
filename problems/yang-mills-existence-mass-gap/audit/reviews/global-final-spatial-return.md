# High-level tails, local trace integrals and the two-dimensional example

I verified the workspace-root Stack+ packet 3f1e3d18816d19ca28ce694f6cf3db1920668492d44edee0e9843f69acd0c8cd at work/channel14/global-gauges.tex SHA-256 0046c50a2756bf1d94eda5cb7b5cfc25c2834c4dfc23861bb3e39ee73a5729e0. Section 6 passes at the stated regularity, including the two-dimensional application for smooth data. The maximal argument also gives a stronger lower bound for the lower limit of the tails, recorded below.

## Truncation and the trace identity

The local forms of a $W^{1,2}$ connection in smooth trivializations belong to $L^4$ in dimension four. In particular $a_0$ may be chosen in $L^4$ on the fixed finite cover and $F_A\in L^2$. If $h$ is a Sobolev section with weak $p$ derivative for $p=2$ or $4$, the coordinate derivative is integrable and satisfies the required pointwise upper bound. On the complement of the global maximal set, the usual comparison of means on concentric dyadic balls controls the difference of Lebesgue representatives on each smaller chart. The common-ball comparison for close centers uses the fixed positive chart buffer, and for the remaining distances one uses boundedness of the group. Extension of the individual matrix coordinates and a partition of unity are legitimate in the associated vector bundle. Derivatives of transition maps need no uniform bounds over bundles, since the covariant derivative of each cutoff contribution is estimated in its own chart. Each such estimate costs only $C\lambda+C a_0$ at large $\lambda$, with the coefficient independent of the bundle. The transition derivatives ensure local Lipschitz continuity for the fixed smooth bundle but do not enter the uniform covariant bound.

The matrix one-form $a=\tau^*\nabla_A\tau$ is globally an ordinary matrix-valued form, since the structure group acts by left orthogonal multiplication on the associated matrix bundle. In a chart it equals $\tau^*d\tau+\tau^*A\tau$. Differentiating the latter gives $d\tau^*\wedge A\tau+\tau^*dA\tau-\tau^*A\wedge d\tau$. In $(\nabla_A\tau)^*\wedge\nabla_A\tau$ the extra quadratic term is $-\tau^*A\wedge A\tau$, which is cancelled by $\tau^*F_A\tau$. The identities hold by the weak product rule with Lipschitz $\tau$. Therefore $a\in L^4$ and $da\in L^2$ without requiring a classical second derivative of $\tau$.

For mollification in charts use localized forms $a_j=\chi_j a$ with compact support there. Their derivatives are $\chi_j da+d\chi_j\wedge a\in L^2$. Chartwise convolution approximates simultaneously in the stated two norms, so summing over the fixed partition gives smooth global approximants in that graph norm. The curvature approximants converge in $L^2$, their trace squares in $L^1$ and the Chern–Simons three-forms in $L^{4/3}$. The smooth identity follows by graded cyclicity, including the cancellation $\operatorname{Tr}(a^{\wedge4})=0$. Passing to distributions is justified and the unweighted integral is zero on a closed oriented manifold.

On the agreement set locality gives $\nabla_A\tau=\nabla_A h$ almost everywhere. There $h$ is orthogonal, $(\nabla_A h)^* h=-h^*\nabla_A h$, and $(\nabla_A\tau)^*\wedge\nabla_A\tau=-a\wedge a$. This computes $F(a)=h^*F_Ah$ directly from the weak identity, avoiding any differentiation of a restriction to a merely measurable set. The remaining integral on $D_\lambda$ costs at most a fixed multiple of $\lambda^4\operatorname{vol}(D_\lambda)+\int_{D_\lambda}(a_0^4+|F_A|^2)$. Only the first term can persist in the limit.

## A stronger tail consequence

Let $B=\limsup_{t\to\infty}t^p\operatorname{vol}\{f>t\}$ and $b$ the corresponding lower limit. The first weak maximal estimate yields
\[
 \lambda^p\operatorname{vol}(D_\lambda)
 \le C\lambda^{p-1}\left(\int_{\{f>\lambda/4\}} f+
                          \int_{\{a_0>\lambda/4\}}a_0\right).
\]
Indeed where $f+a_0>\lambda/2$ the larger of the two is above $\lambda/4$. The second term vanishes after multiplication by $\lambda^{p-1}$ since $a_0\in L^p$. For every $\epsilon>0$ the first integral is, for sufficiently large $\lambda$, bounded by
\[
 \frac{p}{p-1}(B+\epsilon)^{1/p}
              \operatorname{vol}\{f>\lambda/4\}^{1-1/p}.
\]
This follows by integrating the minimum of the high-level weak bound and the measure of the indicated set. Below the cut level the same majorant remains valid because the measure of that set is at most $(B+\epsilon)(\lambda/4)^{-p}$. Taking a sequence attaining $b$ at $t=\lambda/4$ and then decreasing $\epsilon$ proves
\[
  \left|\int_M \operatorname{Tr}(F_A\wedge F_A)\right|
                        \le C B^{1/4} b^{3/4}
\]
in the four-dimensional case. Thus nonzero charge precludes even a subsequence of vanishing fourth-power tails when the weak fourth norm is finite. The degree bound on the circle bundle below similarly gives $|j|\le C B^{1/2}b^{1/2}$ at $p=2$.

## Localization and lower examples

The maximizing bracket construction yields a copy of $\mathfrak{su}(2)$, since the three cyclic brackets are the respective missing unit vectors times a common nonzero constant and the three vectors are orthogonal. The integrated homomorphism can have a kernel, but its derivative is injective on this subalgebra, and $\operatorname{Tr}(X[Y,Z])$ is nonzero by the common bracket relation and faithfulness. The trace three-form therefore pulls back to a nonzero multiple of the invariant volume form. With a radial cutoff equal to one at the gluing collar, the Maurer–Cartan boundary calculation in the local ball gives a fixed nonzero trace integral and the action in four dimensions is invariant under Euclidean scaling up to the fixed chart metric constants.

On a nonorientable manifold all the balls can be placed inside the same fixed oriented chart with a fixed outer cutoff. The varying bundles may be trivialized outside the inner balls by the construction. There is no need for a consistent orientation outside the chart supporting the cutoff. On its fixed derivative collar the curvature is zero. The good portion contributes at most $C\int f^3\le C\|f\|_{4,\infty}^3$ by integration of the level sets. On the bad portion the ordinary Chern–Simons expression costs $C\lambda^3\operatorname{vol}(D_\lambda)=o(1)$ with $\lambda$ taken sufficiently large for that particular smooth example. No uniform bound on the connection forms of the whole sequence is assumed. The limit is taken at fixed bundle first, leaving constants in the final inequality independent of $j$.

For the circle bundle $a$ may be treated in the complex line representation, or as a real matrix form with its single skew generator. On the good set $\tau^*F_A\tau=F_A$ and $a\wedge a=0$. Pairing with the closed area form from the second sphere gives an integral proportional to $j$, while the exact derivative contributes zero. The discrepancy bound on the bad set uses just $\lambda^2\operatorname{vol}(D_\lambda)$ and vanishing integrals of $a_0^2$ and $|F_A|$. On the two-sphere itself the same calculation needs no test form and excludes a strong Sobolev section on the Hopf bundle. The final small-curvature obstruction on the trivial bundle follows by differentiating $d h_t/t\to-X\alpha h_0$ distributionally and using $d\alpha\ne0$.

The independent integer controls in work/dynamics-resume/global_final_check.py, SHA-256 5048a7e53355824d9d7d07a8ce03cf98a7a04b6babef5925a562ea0a97c46ca5, check 192 curvature identities, 32 graded trace cancellations and 4,000 discrete tail inequalities. Reversing the sign of the derivative wedge term fails all 192 tests.
