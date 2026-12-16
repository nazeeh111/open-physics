# Fast slices of the localized Wilson kernel

I verified root Stack+ packet 7c74f52b9913263be9260842adfa53590f7a6add23244ab40edae285678e5795 against work/channel14/power-pressure.md SHA-256 520cff26a6cadb91cf022ae21d16364369544e10a608756d7ce387f058195bd5. The fast-space selection, uniform chart bound, compression and trace comparison pass. I checked the interfaces to the lower bound and extreme periods. This report concerns the logarithmic pressure bound. It does not reprove the contour argument.

## Localization and the moving chart

At low potential one can use any reference $U_*$ in the initial windows. In particular the link values on the far set are fixed in $U_*$ throughout the subsequent comparison. The projected kernel is unnecessary at this stage. Nonnegative pointwise majorization bounds bilinear tests once they are replaced by absolute values. The partition-of-squares argument on the other coordinates uses Cauchy in the centers. The full far kernel is retained with its cutoff until Schur is applied. That cutoff need not produce a positive semidefinite convolution.

Write $\delta=\sigma^2/r^2\le r^2$. The overlap loss of the near-window cut reduces the kinetic coefficient to $\beta(1-C\delta)$. In normal coordinates $|x|,|y|\le Cr$,
\[
 |\exp x-\exp y|^2\ge(1-Cr^2)|x-y|^2 .
\]
For example, the minimizing geodesic stays in a chart of radius $C' r$, the metric there differs from identity by $O(r^2)$, and squared chord and squared intrinsic distance differ by $O(\mathrm{dist}^4)$. This also follows from the skew symmetry of the linear term in the left exponential differential. The Euclidean convolution with $\beta'=\beta(1-C'r^2)$ consequently costs at most $e^{CNr^2}$ after accounting for the two square-root Haar densities and normalization. One may now drop all windows and low-potential indicator constraints except the enlarged convex balls. In particular the preceding estimate uses no variable width in a coordinate which has been dropped.

For the tilt, $1-|\phi|^2$ is proportional to $|I-\mathrm{Ad}\,P|^2$ with the defining representation. Products from fields both in the enlarged chart differ by at most $C Rr$ in an unchanged column, with additional $O(1)$ per column meeting a far link. The differences of neighboring normalized traces obey the corresponding two-column bound. Hence $F(U)\le 2F(\bar U)+C(MR^2r^2+j)$ for every comparison center $\bar U$ in the same enlarged chart with any fixed far field. This estimate may first be evaluated at a minimizer of $F$ on that compact set. It is uniform in the subsequently fixed slow value and fast mean. Thus one can remove the tilt before taking fast norms, and use the fast means for the trace gain without any slow-coordinate exchange. The multiplier cost for $R\le r^{-1/2}$ is $C(Nr^2+j)$. For larger $R$ the entire tilt is at most $C N/R^4\le CNr^2$.

The incidence convention must count occurrences, including a repeated edge for $R=1$. A mixed plaquette based on a long edge and a short self-loop is a commutator with two short coordinates at different columns. The long edge occurs in both directions. Its two derivative contributions are the same variable with two transports. At any field, with $S_i=\mathrm{Ad}(U_i)\tau_i$, the derivative multiplied on the right by the inverse face is exactly
\[
 z_i+S_i z_j-\mathrm{Ad}(U_p)(S_j z_i+z_j).
\]
Thus the ideal differential $D$ differs by $O(|I-U_p|)$ per incident variable, also at these repeated edges. The operator norm bound follows either from bounded row and column sums or from Cauchy per row and bounded incidence. The short direction of period two has two distinct positive edges, hence no additional identification of variables.

## Fast directions and compressed inverse bounds

Write $X_*$ for the three copies of $\Delta_*=d_*^*d_*$. The off-diagonal entries of $L_*=D_*^*D_*+d_*d_*^*-X_*$ are $S_i S_j^{-1}-S_j^{-1}S_i$. Each is a translate of a pointwise operator bounded by an incident plaquette chord. For safety remove from $W_0$ all variables touched by either index of such an entry for a dropped plaquette, and the variables in the dropped plaquette itself. This costs $C J_0$ dimensions. There is no inverse-frequency loss in that removal. The bound
\[
 J_0\le C(j+N\sigma^2/r^2)\le C(j+Nr^2)
\]
uses the fixed reference potential, with $\sum|I-U_{*,p}|^2=2V_*$. All derivatives of good terms at nearby points are bounded, and the change in their first derivatives is $O(r)$ per incident variable. For $z\in W$, the contribution of dropped rows to $D_*z$ vanishes and $d_*^* z=0$. Thus at every point in the product balls
\[
   \langle z,\mathrm{Hess}\,V_g\,z\rangle\ge
        \langle z,X_*z\rangle-Cr\|z\|^2\ge \tfrac12\langle z,X_*z\rangle
\]
after choosing $A$. Only the form of $X_*$ on $W_0$ is being used, so imposing the further coordinate constraints preserves it.

For slow variables $a,b$ and one fast Gaussian convolution $K$, write $M_a$ for the multiplication by the square root of the fast magnetic factor and the convex section indicator. Then
\[
 |\langle M_a f_a,K M_b g_b\rangle|\le
   \sup_c\|M_c K M_c\|\;\|f_a\|_2\|g_b\|_2.
\]
Indeed use $K^{1/2}$ on both functions. Integrate this against the slow Gaussian, a contraction. Sections of zero intrinsic volume can be ignored unless the fast dimension is zero, which is the single-point kernel convention. The restriction of a positive definite Gaussian kernel is still positive semidefinite.

At a fixed slow value the cyclic covariance estimate follows by subtracting the stated positive quadratic form. The remaining potential on the product of convex sections is convex. Its supporting affine minorants extend it as a convex function, since for a smooth potential on the compact convex domain the supremum of the affine supports agrees with it there. One can then add increasing convex penalties for distance outside and smooth. The Brascamp–Lieb bound holds for arbitrary linear tilts by the same argument, giving Gaussian upper bounds for centered moment generating functions. On the time diagonal of the cyclic inverse the scalar frequency sum tends at each $s\ge Ar$ to
\[
 \int_{0}^{2\pi}\frac{d\theta}{2\pi(\beta'(2-2\cos\theta)+c\beta s)}
       \le C\sigma^2/\sqrt s.
\]
At fixed parameters the convergence is uniform on the bounded spectral interval. No interchange with $r\downarrow0$ is needed.

Here is a detail needed to turn this into a coordinate bound. Let $J$ be the inclusion $W\to\mathcal H_{\rm links}$. For a positive definite matrix $A$, for every $v$ one has
\[
 \langle v,J(J^*AJ)^{-1}J^*v\rangle
   =\sup_{u\in W}\{2\langle v,Ju\rangle-\langle Ju,A Ju\rangle\}
     \le \langle v,A^{-1}v\rangle.
\]
Apply this with $A=X_*+(r+t)I$ and integrate against $t^{-1/2}dt/\pi$. Since $X_W\ge Ar$, this bounds the full embedded diagonal of $X_W^{-1/2}$ by a constant multiple of that of $(X_*+rI)^{-1/2}$. Simply estimating a compressed inverse by the compression of the inverse would be insufficient for the claimed diagonal estimate. The same argument applies to the trace tangent at $\mathrm{Hess}_W V_g$, by $\omega'(s)\le s^{-1/2}$ and inverse square root order.

For the trace comparison with the unrestricted Gaussian, take the normalized cyclic probability with the convex indicators. The cyclic mean is stationary, belongs to the section and may depend on the time length $l$. Subtract the Taylor polynomial of $V_g$ at that mean. The constant gives the retained $-\beta V_g$ term, the linear part integrates to zero, and the cubic residual has expectation at most $C N\beta\sigma^3=C N\sigma$ per slice by bounded incidence and the coordinate estimate above. Nonnegative relative entropy against the translated cyclic Gaussian gives the upper bound with the Gaussian log normalization. Its limit divided by $l$ is $-\tfrac12\operatorname{Tr}_W\omega((\beta/\beta')\mathrm{Hess}_W V_g)$. This uses the positive lower spectral endpoint at fixed $r$ and bounded upper endpoint. It is uniform over means at fixed parameters. The previously uniform bound on the tilt therefore applies at every $l$ before the limit.

## Full trace and the gradient subtraction

Use $T$ for the differential of each exponential chart at the mean, left-trivialized and equal to identity on far links. Its integral of orthogonal adjoint maps satisfies $T-I=O(r)$ and $T^*T=I+O(r^2)$, whence the trace comparison by relative singular values costs $C N r^2$. The former reference bad plaquettes are controlled by their old value and the $O(r)$ change on the remaining edges. Far values at the mean stay fixed. This proves
\[
 V(\bar U)\le V_g(\bar x)+C(V_*+r^2J_0)
             \le V_g(\bar x)+C(Nr^4+jr^2).
\]
With $R\le r^{-1/2}$, the coefficients $r^{-3/2}$ and $R^4$ are at most $r^{-2}$, so the loss is absorbed up to $C(Nr^2+j)$ by $\beta\ge r^{-4}$. The heat-walk lower bound and the off-diagonal cancellation from the Hodge review apply to $X+L$ before conjugation by $T$.

On $W$, $d^*T$ has norm $O(r)$ because the reference adjoint vanishes there. The Hessian error is a sum of local forms bounded by $C |I-\bar U_p|\sum_{e\in p}|z_e|^2$. Tangency at the fast Hessian and the embedded diagonal bound therefore charge
\[
   C N r^2+C\sum_{\rm good}|I-\bar U_p|
     \le C N r^2+C_\epsilon N\sigma^2+\epsilon\beta V_g(\bar x).
\]
The codimension of $W$ inside $W_0$ is already paid. For the other part of $\ker d_*^*$, the count $m\le CN(r^{3/2}+r/R)$ follows by min-max for the compression of $X_*$. Its trace of $Y$ is at most $C(mr+\sqrt{mN}\,r^2)$ by the Hilbert–Schmidt estimate on $L_*$ and the $O(r)$ total perturbation of the operator in norm. Thus the $\omega$ trace is bounded by
\[
 C\left(m\sqrt r + m^{3/4}N^{1/4}r\right)\le C N (r^2+r^{3/2}/R).
\]
For the last inequality write $h=r^{3/2}+r/R$. Then $h\ge r^2$ implies $h^{3/4}r\le h\sqrt r$.

On the high scalar subspace $\Delta_*>K r^2$ the isometry $Z=d_*\Delta_*^{-1/2}$ has
\[
 \|d^*T Z f\|\ge \|\Delta_*^{1/2}f\|-C r\|f\|
                    \ge \tfrac12\|\Delta_*^{1/2}f\|.
\]
Take $K$ large first. The remaining gradients cost at most $C N r^2$ by counting, with any exact kernel omitted. For $B=(d^*TZ)^*(d^*TZ)$ the trace of $\omega(B)$ is at most $\operatorname{Tr}\omega(\Delta)+C N r^2$ by $ZZ^*\le I$ and $TT^*=I+O(r^2)$. Trace concavity gives the incremental term at most
\[
 C\|DTZ\Delta_*^{-1/4}\|_{\rm HS}^2
 \le C r^2\operatorname{Tr}_{\rm high}\Delta_*^{-1/2}
       + C\|D_*d_*\Delta_*^{-3/4}1_{\rm high}\|_{\rm HS}^2 .
\]
The commutator $D_*d_*$ is a curvature multiplication and shift. For high modes, the negative powers are bounded by constant multiples of the corresponding regularized powers with shift $r^2$. The site diagonal bound therefore gives $C N r^2+C V_*(1+|\log r|+1/(Rr))\le C N r^2$. No commutation between $T$ and the gradient projection is required. Combining the pinched estimates leaves the factor of two in front of $\operatorname{Tr}\omega(\Delta)$, as needed.

## Extreme periods and controls

The site heat diagonal estimated at $t\le r^{-2}$ costs $C t^{-1}(t^{-1/2}+R^{-1})$ for $t\ge1$ by $Hr\ge1$. At $t>r^{-2}$ insert the exponential tilt and use $C r^2(r+R^{-1})$. These give the stated resolvent integrals uniformly when $R=1,2$ or $R\gg H$. In the Gaussian lower bound the explicit override to $s=1$ for all transverse frequencies below $r^2$ is important on a long circle. For the remaining transverse modes the regularized half inverse has bounded diagonal. The longitudinal high inverse comes with the logarithm $L=1+|\log r|/R$, and the lower-bound losses $r^2 L^3$ are controlled by $\Lambda$, since $r^{1/2}(1+|\log r|)^3$ is bounded. The exterior absolute error and the far-set entropy are absorbed using $N r^2\ge1$, $r^2/\sigma^2\ge r^{-2}$. For $r=\epsilon'/R^2$, $\Lambda=(\epsilon'^2+\epsilon'^{3/2})/R^4$. The order of the small constants in the plan is sufficient.

The exact rational control work/dynamics-resume/power_spatial_check.py SHA-256 6d5b49c6251c24e72a32417fec000ec52c57cbb956148609f733a4eff1de5f63 checks 576 compressed resolvents, rejects 170 instances of the diagonal shortcut, tests 96 single-coordinate estimates and 16 repeated-edge corrections relevant to the earlier pressure review, and checks 160 anisotropic free frequency counts and 288 scale profiles. It detects 270 failures from dropping the small dimension factor in low-mode estimates. These tests check finite identities and sensitivities. The proof above handles the limits.
