# Fast slices and entropy in the Wilson pressure comparison

I verified Stack+ packet 7c74f52b9913263be9260842adfa53590f7a6add23244ab40edae285678e5795 and work/channel14/power-pressure.md, SHA-256 520cff26a6cadb91cf022ae21d16364369544e10a608756d7ce387f058195bd5. The fast-slice upper bound passes with the embedded inverse and fixed-mean qualifications below. I checked its interface with the trace pinching and the final tilt absorption. The bound concerns extensive log norms at fixed regulators. It is compatible with a gapless spectrum on a subsequent family.

## The fixed center and choice of subspace

All preliminary steps for the far-link decomposition are as in short-pressure-return.md. Here the improved metric distortion is valid uniformly when $\|x\|,\|x'\|\le Cr$ in one link. Indeed
\[
 |\exp x-\exp x'|^2\ge(1-C'r^2)|x-x'|^2 .
\]
The second-order part $\tfrac12(x^2-(x')^2)$ is Hermitian while $x-x'$ is skew, so there is no cubic inner product. The higher difference is $O(r^2|x-x'|)$ by the derivative form of Taylor. The exponential-coordinate Haar density is even and smooth on this fixed chart. Combined with the window costs $\sigma^2/r^2\le r^2$ this yields the uniform normalized Euclidean convolution with $\beta'=(1-Cr^2)\beta$. Absolute values may be applied to the original kernel before any enlargement of supports. Fix one low-action reference point $U_*$ in the nonempty local support of the near windows. The norm bound will be uniform over such choices, so a measurable global selection of references is unnecessary.

Discard the action rows involving a far edge or having reference chord greater than $r$. The latter count is at most $C N\sigma^2/r^2\le C N r^2$. Their row incidences and the finitely many extra neighboring coordinates needed to null the bad terms of $L_*$ have total size $O(J_0)$. For example an off-diagonal commutator $\partial_i\partial_j^*-\partial_j^*\partial_i$ evaluates at a neighbor displaced by $e_i-e_j$, multiplied by the defect at the adjacent face. Both involved coordinates can be zeroed at fixed cost per bad face. On $W$ all ideal bad rows vanish, $d_*^* w=0$, and
\[
             \|D_{*,g}w\|^2\ge
                    \langle w,X_W w\rangle-Cr\|w\|^2 .
\]
This uses bounded row and column sums of the remaining commutator. On the enlarged chart each good retained face differs from its reference by $O(r)$ and its true derivative differs from the ideal one by $O(r)$ on that stencil. Bounded incidence bounds the operator norm of their difference by $Cr$, including left exponential coordinate errors and repeated links. The second differential multiplied by the actual good face defect is $O(r)$ in operator norm. Thus $\operatorname{Hess}_W V_g\ge c X_W$ uniformly for a fixed sufficiently large $A$ and sufficiently small $r$. This subspace is independent of every interior coordinate and of the cyclic time length. The restriction may be zero dimensional, in which case the Gaussian factors below are interpreted as one.

## Fiber estimate with a slow-dependent tilt

Decompose a near log vector as $s+w$ with $w\in W$ and $s$ in the orthogonal complement within the near coordinates. The domain is the convex product of Euclidean link balls, with slice $\mathscr D_s$. Empty slices and slices of zero $W$-dimensional measure give zero contribution. On positive slices the untilted fast transfer is
\[
   T_s=m_s C_W m_s,\qquad
   m_s(w)=1_{\mathscr D_s}(w)\exp(-\beta V_g(s+w)/2)
\]
on $L^2(W)$, with normalized convolution $C_W$ of variance $1/\beta'$. This operator is positive trace class by the Hilbert–Schmidt factorization through $C_W^{1/2}m_s$ and finite measure of the slice. The cyclic law for $\operatorname{Tr}T_s^\ell$ is absolutely continuous on $\mathscr D_s^\ell$ and has one common mean $s+\bar w_{s,\ell}$ by cyclic symmetry.

Use a common far assignment from $U_*$ and the mean log for the other links to define $\bar U_{s,\ell}$. This lies in the closed enlarged product chart by convexity. For every near input in this slice and **every** far input,
\[
 F(U)\le 2F(\bar U_{s,\ell})+C M R^2r^2+C j .
\]
On a short column without far links the product difference is at most $C Rr$ by telescoping. The site term is a fixed multiple of the squared chord of its adjoint, and the spatial twist is a squared difference of normalized traces. Use $|v|^2\le2|v_0|^2+2|v-v_0|^2$ on these observables and bounded costs on the at most $Cj$ remaining terms. This improves on using a first-order Lipschitz bound. Multiply by $\gamma\le c_0/R^3$ to obtain an extra log error $O(N r^2+j)$. For $R\ge r^{-1/2}$ the trivial bound $\gamma F\le CN/R^4\le CNr^2$ suffices. The mean at each fixed $\ell$ is measurable in $s$ by the finite integral formula and positive denominator on the contributing slices.

After this pointwise estimate, remove the far variables by their independent truncated convolution norms. For the near kernel the tilt bound can be represented by a scalar endpoint weight $a_{s,\ell}$ with
\[
       2\log a_{s,\ell}=2\gamma F(\bar U_{s,\ell})+O(Nr^2+j).
\]
By Cauchy in the square-root convolution, for any two slow slices
\[
  |\langle m_s f_s,C_W m_{s'} f_{s'}\rangle|
   \le \sqrt{\|T_s\|\|T_{s'}\|}\|f_s\|_2\|f_{s'}\|_2 .
\]
The slow convolution has norm one. Thus the near norm is at most $\sup_s a_{s,\ell}^2\|T_s\|$. This uses the same slow coordinate and the same mean for the tilt and fast Hessian in each final factor. It does not require optimizing the full tilted and untilted kernels at the same point. This estimate holds for every $\ell$.

## Concentration and compressed diagonals

For each fixed positive slice, put $J:W\hookrightarrow\mathbb R^{3m}$ for the isometric inclusion and let $X_W=J^* X_*J$. The negative log density in the cyclic fast law has Hessian at least
\[
    \mathcal L=\beta'\Delta_\ell\otimes I
                            +c\beta I\otimes X_W
\]
on the convex product slice. Any linear tilt preserves this inequality. One way to include hard walls in the Brascamp–Lieb inequality is to subtract the quadratic of $\mathcal L$, extend the convex residual by the supremum of its supporting affine functions on the closed slice, add $j'\operatorname{dist}(\cdot,\mathscr D_s^\ell)^2$, and regularize these convex functions by smooth compactly supported mollifiers. The residual has bounded gradients on the compact slice and a global affine lower bound. The positive quadratic controls all linear tilts and second moments during passage to the limit, first removing mollification at fixed $j'$ and then sending $j'$ to infinity. This gives covariance bounded by $\mathcal L^{-1}$. Equivalently log-concavity of the convolution of the residual density with the Gaussian implies concavity of $\log Z(t)-\langle t,\mathcal L^{-1}t\rangle/2$ in linear tilt $t$. Integrating the second derivative on the line of a linear test yields the centered sub-Gaussian estimate.

At one time, for an eigenvalue $x\ge Ar$ of $X_W$, the temporal resolvent diagonal is
\[
 \frac1{\beta'}\frac{1}{2\sinh \omega(h)}
                 \frac{1+e^{-\ell\omega(h)}}{1-e^{-\ell\omega(h)}},
 \qquad h=c(\beta/\beta')x .
\]
For sufficiently large $\ell$ at fixed $r$ this is bounded by $C\sigma^2 x^{-1/2}$, uniformly in the slice and the other fixed data. The passage to individual link coordinates needs the embedded inverse inequality
\[
     J(J^* B J+t)^{-1}J^*\ \le\ (B+t)^{-1}
\]
on the full space for $B>0$ and $t\ge0$. The left variational supremum is restricted to vectors in $W$ while the right supremum allows all vectors. Integrating against $t^{-1/2}\,dt/\pi$ gives the analogous inequality at power $-1/2$. Apply it to $B=X_*+rI$ using $X_W\ge Ar I$. This bounds the embedded diagonal of $X_W^{-1/2}$ by the corresponding diagonal of $C(X_*+rI)^{-1/2}$. The heat estimates of the packet give a uniform constant. Merely sandwiching $B^{-1}$ by orthogonal projections and looking at its diagonal would not justify this step.

Consequently each Lie-coordinate centered third absolute moment is at most $C\sigma^3$. The group and local stencil dimensions are fixed, so the expected absolute cubic remainder in $V_g$ for any time is at most $CN\sigma^3$. All time derivatives in the kinetic term are already quadratic without a remainder.

## Entropy and trace limits

Translate the cyclic variables by the common mean. Let $P$ be the actual probability density, and let $Q$ be the Gaussian on the full fast cycle with the same kinetic term and on-site Hessian $H_s=\operatorname{Hess}_W V_g(s+\bar w_{s,\ell})$. For the corresponding negative log weights $F_P,F_Q$ before normalization,
\[
   \log Z_P
      =\log Z_Q-\mathbb E_P(F_P-F_Q)-H(P\mid Q)
      \le \log Z_Q-\mathbb E_P(F_P-F_Q).
\]
Use the same Gaussian kinetic normalization for both. The wall indicator is one $P$-almost surely, the linear term vanishes by the definition of the mean, and the Taylor remainder costs $CN\ell\sigma$ after multiplying by $\beta$. Thus
\[
  \ell^{-1}\log\operatorname{Tr}T_s^\ell
  \le -\beta V_g(s+\bar w_{s,\ell})
  -\tfrac12\operatorname{Tr}\omega((\beta/\beta')H_s)
  +CN\sigma
  -\ell^{-1}\operatorname{Tr}\log(1-e^{-\ell\omega((\beta/\beta')H_s)}).
\]
The last positive error is at most $C N e^{-c\ell\sqrt r}/\ell$ for sufficiently large $\ell$ because $H_s\ge cAr I$. The determinant formula follows by multiplying the scalar eigenvalues $h+2-2\cos(2\pi j/\ell)$, whose product is $2\cosh(\ell\omega(h))-2$. This is uniform in **all** slow slices and local windows at fixed regulators. Since $\|T_s\|^\ell\le\operatorname{Tr}T_s^\ell$, the use of the $\ell$-dependent mean in the tilt bound is legitimate without converging means. Combine the entropy inequality with the pointwise fast trace comparison for each such mean, take the supremum, and finally let $\ell\to\infty$ at fixed $H,R,\beta,r$.

## Interface with the pinching estimate

At the mean keep all far links at the reference. Dropped faces then cost at most $C(N\sigma^2+J_0 r^2)\le C(Nr^4+jr^2)$ by the reference energy and the chart bound. The full Hodge trace error $Cr^{-3/2}V(\bar U)$ and the winding error $CR^4V(\bar U)$ for $R\le r^{-1/2}$ together cost at most $C(Nr^2+j)$ plus an arbitrarily small fraction of $\beta V_g(\bar x)$ by decreasing $r_0$. The off-diagonal first trace variation cancels against each spectral projection of $X$. The tangency calculation on $W$ uses precisely the embedded diagonal bound above and $\omega'(x)\le1/(2\sqrt x)$. The absolute chord sum is bounded by $C\sqrt{N V_g}$, absorbed by $\epsilon\beta V_g+C_\epsilon N\sigma^2$. The low transverse count $m_{\rm low}\le C N(r^{3/2}+r/R)$ gives both $m_{\rm low}\sqrt r$ and $m_{\rm low}^{3/4}N^{1/4}r$ of order at most $C N\Lambda$. On the longitudinal block the perturbation from $d_*^*$ to $d^*T$ is $O(r)$, so discarding reference gradients below $K r^2$ gives the claimed lower comparison with $\Delta_*$ when $K$ is chosen first. The curvature term is at most $C V_*(1+|\log r|+1/(Rr))\le C N r^2$. These bounds absorb all errors in the same mean-dependent pressure estimate before taking the fast supremum. The far-link cost remains $\exp(Cj-cjr^2/\sigma^2)$, summable over subsets at log cost $O(N r^2)$. Finally $Hr\ge1$ gives $Nr^2\ge1$, sufficient to absorb the loss from the originally discarded high-action endpoints.


I ran python3 -IB work/infrared-resume/power_pressure_check.py at SHA-256 3c71830862dfa44122d6cd0eb622ec92be449263726e636c4773e6eabb415102. The rational checks cover 240 embedded resolvent identities and 56 cyclic determinants and diagonal inverses, including the one- and two-time cycles. In 35 controls the diagonal of the projected ambient inverse exceeded the unprojected diagonal, distinguishing the variational compression argument from the unsafe shortcut.
