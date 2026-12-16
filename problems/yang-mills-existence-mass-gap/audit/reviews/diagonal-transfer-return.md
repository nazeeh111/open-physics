# Diagonal Wilson transfer and pressure comparison

I verified Stack+ packet 6544d1651baa41372c393e99d42326a81d535a0c21a9e585c4b18749db1f8bf3 at the workspace root and audited work/diagonal14/plan.md SHA-256 eaa2e5dd0203b7f02582eabe02abfde9b8049f67c12735cf252e90a91cc9ab38. The diagonal geometry, entropy comparison and analytic loss pass under the common residual-density and wall hypotheses. I used the two-layer construction of thermal-continuation §2, the shorter-square comparisons under review in crossing-pressure-v3 §§6–8 and the thin-wall implication of plateau-walls. The following details specify admissible grids and all normalization factors. This conclusion alone does not establish equality of the residual densities.

## Coordinates and layers

Use step counts $p=P/a_N$ and $\ell=s/a_N=cp$ with $\ell$ a multiple of four. On the lifted cylinder use $q=t+x\in\mathbb Z$, $m=x-t\bmod 2\ell$. Vertices of a layer have $m\equiv q\bmod2$. There are $\ell p^2$ vertices per layer, since only one parity is used. The quotient of the original square by the coordinate periods amounts to the identifications $(q,m)\sim(q,m+2\ell)\sim(q+\ell,m+\ell)$, with the last relation understood as a separate generator. In a fundamental strip $0\le q<\ell$ add $\ell$ to m at the seam. The shift by $\ell$ is an involution preserving parity and is a unitary S on the layer Hilbert space.

Store the y,z links on one layer and standard Gaussian variables for the tx plaquettes with centers there, at the opposite m parity. Each has two triangular paths between vertices with $m-1,m+1$ on that layer, via a prior or a following vertex. At a group transport g the half factor is $\exp(\sqrt{\beta}\,u\cdot\iota(g)-\beta)$. The Gaussian contraction has exponent $\beta\|\iota(g)+\iota(h)\|^2/2-2\beta=-\beta(1-\Re\operatorname{Tr}(gh^*)/d)$. Thus all factors restore the original weight exactly. A strip uses full mixed transverse plaquettes, half the yz plaquettes on each end, and the triangular factors. Advancing x,t links are integrated there. The resulting kernel is real positive and Hilbert–Schmidt by finite Gaussian exponential moments. Reflection at a layer fixes m and reverses q, interchanging advancing links with reversed links. Under like-parity translations the strip kernels alternate between B and its adjoint, so D for two successive strips with the initial parity fixed is positive trace class. The same m translation on each parity intertwines the kernels. The true square has partition function $\operatorname{Tr}D^{\ell/2}S$. The ordinary untwisted power is a different quantity.

With $Z_0=Z(P^4)$, normalize by $\widetilde D=D Z_0^{-2c/p}$. Two layers cover $2\ell p^2$ sites in $p^4$ units. Thus
\[
 V^{-1}\log\operatorname{Tr}\widetilde D^{\ell/2}S=F(c,c),\qquad
 V^{-1}\log\operatorname{Tr}\widetilde D^w=G(w/p,c).
\]
In fact the latter quotient has coordinate periods $(w,w)$ and $(\ell,-\ell)$ in steps. For $\ell/w\in\mathbb N$ they also have basis $(w,w),(0,2\ell)$ up to a sign. The shifted ordinary transfer bound gives $G(w/p,c)\le F(w/p,2c)$.

## Entropy of the diagonal pattern

Take k blocks with even strip width u and common even gap g, $k(u+g)=\ell$. Start each block on the chosen parity. The variables of a block include distinct endpoint layer variables, internal layer and advancing link variables, and all their Gaussian auxiliaries. Let $\lambda_u$ be the internal measure normalized by $Z_0^{-cu/p}$. Its two-endpoint marginal kernel is $\widetilde D^{u/2}$ against the product of the two layer reference measures. Put $L=\widetilde D^{g/2}$ and $h(y)=\sqrt{L(y,y)}$. Pointwise Cauchy–Schwarz gives $0\le L(y,z)\le h(y)h(z)$, including at the seam since $h(Sz)=h(z)$. This inequality follows directly by writing each integer power as a product with an adjoint, including $g=2$ through the original single-strip kernel. There is no hypothesis of positive sign for a general twisted operator. The finite Gaussian exponential bounds justify the diagonal identity $\int h^2=\operatorname{Tr}L$ and every integral on the unbounded Gaussian coordinate space.

The joint law of the k blocks relative to their internal measures has one factor L per gap, the last one with its shifted endpoint, divided by the normalized square trace. The single-block reference mass obeys
\[
 \int h(y)h(z)\,d\lambda_u
    =\langle h,\widetilde D^{u/2}h\rangle
    \le\|\widetilde D\|^{u/2}\operatorname{Tr}L .
\]
Normalize these references separately. The relative entropy against this product bounds total correlation from above. The resulting inequality is
\[
 \frac{\operatorname{TC}}V
       \le kG(g/(2p),c)
          +\frac{k u}{2V}\log\|\widetilde D\|-F(c,c).
\]
The same bound holds after observing independent kernels on each block by data processing. The observation dependence regions must stay strictly inside their blocks. The upper bound on the norm term follows by using $\|\widetilde D\|^\ell\le\operatorname{Tr}\widetilde D^\ell$ at $w=\ell$. Thus it costs at most $(ku/(2\ell))G(c,c)$, whose upper limit is $O(ku/\ell)$ even if the norm itself is less than one.

## Divisibility and widths

Take $c=1/Q_r$ for a fixed nested denominator $Q_r\ge7$ and k along the unbounded sequence $Q_{r+l}/Q_r$. Each k stays fixed during both regulator limits. Then $\ell/k$ is a multiple of four in steps for every sufficiently late N. At $A=c/(2k)$ the integral power is $\ell/(2k)$ and $c/A=2k$. Choose even $u\le\epsilon\ell/k$ by rounding down and keep its positive proportional width in the geometry at fixed k and $\epsilon$. There is no need to impose any divisibility on $\epsilon$. For a later nested $k'\ge3k$ use $A'=c/(2k')$. Convexity of the logarithm of the normalized trace in the power gives
\[
   G(g/(2p),c)\le(1-\theta)G(A,c)+\theta G(A',c),
       \qquad \theta=\frac{u k/\ell}{1-k/k'}\le3\epsilon/2 .
\]
Both points have the exact ordinary-axis comparisons, uniformly bounded above from the two-variable profile. Rounding in physical coordinates can have a vanishing relative cost by keeping the retained grid fixed before increasing P.

For the observations use n intervals on the x circle, with horizontal supports trimmed at both sides for the vertical corridors. Vertical x positions can be the same on all k bands, each in one corridor. On one band choose horizontal centers in t within one retained grid step of the ideal q minus the horizontal segment midpoint. Use analogous vertical t intervals centered at the ideal q minus the corridor position. The t intervals at one orientation have disjoint interiors after trimming, with diverging circular gaps. Taking $n\gg k/\epsilon$ leaves a fixed proportional margin to the diagonal band boundary. To avoid the two axes, discard a bounded number of intervals in each orientation on each band and trim by a length tending to infinity and $o(P)$. Fine-grid changes of centers and fixed dependence radii can be absorbed into the trimming. Horizontal segments are isolated from all other pieces of that band by x collars. After dropping them in the total correlation chain rule, the vertical pieces can be isolated using their time collars. This uses only information of an individual piece against the union of the others on that band.

Across different bands, the same x corridors allow domination by alternating full strips U and W in x. At fixed n the upper TC of the whole list is at most $(2n-1)cBV+o(V)$ and the TCs within either sublist are at least $(n-1)cBV+o(V)$ using the slice affinity bound against a single prior full slice. Subtracting gives $I(U_{\rm all};W_{\rm all})\le cBV+o(V)$. This controls the horizontal-vertical cross information without any estimate on the joint pair of crossing axes. The two separate lower bounds against a distant full slice use $\operatorname{TC}(Y_i)\ge\sum I(Y_i;R)-I((Y_i);R)$. Each global term against its own reference slice is bounded using the two-arc estimate and the axis collars. In combining the two orientations subtract at most the one cross information just obtained. Thus the leading lower bound $(2k-3)cB$ is consistent. The loss of order $cB$ is harmless on division by k. At fixed k one may first let the retained error decrease and n increase in the resulting inequalities after the regulator limits. No estimate at a number of observations growing with P follows directly.

## Analytic upper bound

For $a=A$ let the period vectors be $(r a p,a p),(0,2\ell)$ in steps for positive real r with $r a p$ integral. Since $m=2c/a$ is integral, replacing the second generator by m times the first minus the second gives $(2r\ell,0)$. The volume ratio $2rca$ is unchanged. Taking x as transfer direction and dropping the shift bounds the normalized logarithm by $F(a,2rc)$. This is at most $cB+O(a)+o(1)$ for $1/4\le r\le1/2$. For the holomorphic extension normalized by $Z_0^{-2ca z}$ the ordinary temporal transfer gives the bound at $\Re z$ by $F(a\Re z,2c)$ using spectral powers. Non-grid real parts there can be bounded by the neighboring normalized traces by convexity. At fixed P the bounds on a slightly larger positive real compact interval permit normal-family extraction in z. The slit segment is recovered by rounding $r a p$ at fixed P in the cutoff limit. This avoids any need for a strict sign to survive geometric rounding.

At $z=1$ the relative function is exactly the unshifted diagonal power for $A=c/(2k)$, since $c/A$ is an integer. The slit has strictly positive harmonic measure in a fixed bounded domain with positive real parts containing 1. Applying the subharmonic comparison to the logarithm of the absolute value therefore saves a fixed positive multiple of $cB$, independent of k. At fixed k the real and complex upper bounds are uniform on the stated compact segments by the two-variable profile, including converging ratios. Sending k to infinity after the regulator limits gives a contradiction for $B>0$ in conjunction with the lower bound above.

## Controls and remaining scope

The exact script work/wilson-resume/diagonal_transfer_check.py (SHA-256 9d6c437a9bac8cb3b4e23af4eae31c9dc48174c154c3f9583f1f5b8a8d2e0869) checks 2,432 four-dimensional Wilson vertices, all their advancing links and plaquette types, 14,336 nested interpolation coefficients, and three independent scalar positive-transfer traces on side-four and side-six squares. In each scalar test removing the shift gives a different trace. The two-layer and four-layer untwisted comparisons use independent axis summations. These tests verify the geometry and constants.

Without equality of the residual densities the original hard-constraint counterexample has $\phi(s)\to B$ at $s\to\infty$, $s/P\to0$, yet its rescaled two-short-side excess divided by $s/P$ tends to $B\max(r,t)$ at $(rs,ts,P,P)$. Thus slow growth alone cannot replace the smaller square plateau in these steps. That example does not have the Wilson diagonal transfer hypothesis.
