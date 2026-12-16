# A sharp stationary comparison for the common seam

Stack+ packet 7fa13c4a7a45406e7a85b51bd8087fb9afc2e684fdc57937b10edc6790f19edc verifies the workspace draft work/channel14/seam.md SHA-256 255f704c60f091c15c9268b119349cbad995ffda07344f1d1dce0e801118b3a5. I checked the stationary ground-step section. Its identities and elementary bounds pass. The proof below sharpens the comparison by an integrated estimate for the antisymmetric covariance. The lead supplied the sharp scalar optimization and the original stationary formulation. I supplied the integrated estimate, the matrix variant and the equality test.

## Basic identities

Write $x=A+B$, $z=(A-B)/\sqrt 2$, $g=(f(A)-f(B))/\sqrt 2$ and $\mathcal F_s$ for the observation filtration of $Y_s=s x+B_s^{\rm noise}$. Work first with real $f$, centered with norm one in the stationary marginal, and put $r=\mathbb E f(A) f(B)$, $d=1-r$. At each $s$ the observation path given $Y_s$ contributes only an independent Brownian bridge, so all conditional quantities use just $Y_s$. The likelihood cancels the coupling at $\beta$ and leaves a positive kernel before then. The centered posterior covariance form $C_s(f,h)=\operatorname{Cov}(f(A),h(B)\mid\mathcal F_s)$ is positive semidefinite by factoring the exponential kernel as a sum of positive tensor powers against identical endpoint measures. It vanishes at $\beta$. The corresponding antisymmetric form is
\[
 D_s(f,h)=\frac12\mathbb E_s[(f(A)-f(B))(h(A)-h(B))].
\]
The shift bound in the draft also follows by writing the positive coupling as a Gaussian of $A-B$ and completing the square against a linear source. The shifted kernel integral is the inner product of two translates of the same Gaussian convolution, so it is at most the unshifted integral. Consequently $D_s({\rm id},{\rm id})\le I/(2(\beta-s))$ for $s<\beta$.

Set $v(s)=\mathbb E C_s(f,f)$, $H_s=D_s(f,{\rm id})$ and $p_s=\operatorname{Cov}_s(f(A),x)$. Here $H_s,p_s$ are column vectors. By exchange symmetry
\[
 p_s=H_s+2C_s(f,{\rm id}),\qquad
 v(s)=r-\mathbb E |\mathbb E_s f(A)|^2,\qquad
 \mathbb E\operatorname{Var}_s f(A)=d+v(s).
\]
The innovation formula gives $-v'=\mathbb E\|p_s\|^2$ and $v(\beta)=0$, hence $\int_0^\beta\mathbb E\|p_s\|^2 ds=r$. Integrating $-v'/(d+v)$ yields $\log(1/d)$. Summing the mean squares with weights $r_i^{N-1}$ over centered transfer eigenfunctions gives the stated interpolation from one to $W(N)$ after adding the constant. The eigenvalue sum is finite as a trace. Monotone convergence of the integrated nonnegative derivatives justifies differentiation almost everywhere and the logarithmic identity. These assertions are all at fixed finite regulators.

## Integrated antisymmetric estimate

Define the matrix $G_s=\operatorname{Cov}_s(x,x)/2$. Then $G_s=D_s({\rm id},{\rm id})+2C_s({\rm id},{\rm id})$ and $H_s=\mathbb E_s[gz]$ is a martingale. The innovation martingale for $\mathbb E_s F$ has coefficient $\operatorname{Cov}_s(F,x)$ for any bounded fixed $F$. Differentiating a conditional covariance by Itô's product rule gives the drifts
\[
    dG_s=-2G_s^2 ds+d\mathcal M_s,\qquad
    dp_s=-2G_s p_s ds+d\mathcal N_s.
\]
At $\beta$ we have $G_\beta=\mathbb E_\beta zz^*$ and $p_\beta=H_\beta$. Put
\[
 X_s=\int_0^s H_u\,du,\qquad R_s=H_s-2G_s X_s,\qquad
 W=\int_0^\beta\mathbb E\|H_s\|^2 ds,\qquad
 Z=\int_0^\beta\mathbb E\|R_s\|^2 ds .
\]
Since $X$ has finite variation, the identities for $X_s^*G_s X_s$ and $p_s^* X_s$ give
\[
 \mathbb E|z^*X_\beta|^2=\frac{W-Z}{2},
 \qquad
 \int_0^\beta\mathbb E\,p_s^* R_s\,ds
 =\mathbb E\,p_\beta^*X_\beta
 =\mathbb E[g z^*X_\beta]=W .
\]
The first integrand before integration is $2H_s^*G_s X_s-2\|G_s X_s\|^2$. The last equality uses conditional expectation against each adapted $H_s$. Cauchy–Schwarz on the last pair of identities yields
\[
     W^2\le r Z,\qquad 2 W^2\le d(W-Z),\qquad
     W\le \frac{rd}{1+r}.
\]
The proof applies to bounded $f$ immediately. At fixed finite system the underlying link vectors are bounded and conditional expectation is an $L^2$ contraction. Thus the three linear images $H,p,X$ of $f$ vary continuously in the corresponding $L^2$ spaces, and the formulas extend by truncation. Alternatively each nonzero transfer eigenfunction is bounded by the continuous kernel on a compact space.

More generally, let the columns correspond to a finite orthonormal family of centered physical $f_j$ and write $R=\mathbb E[f(A)^* f(B)]$, $D=I-R$ using a row for $f$. The integrated matrices $W=\int\mathbb E H_s^*H_s ds$ and $Z=\int\mathbb E R_s^*R_s ds$ satisfy
\[
     W R^{-1}W\le Z,\qquad 2W D^{-1}W\le W-Z
\]
by the same identities and the Gram matrix inequality on the ranges where inverses exist. For $0<R<I$ this implies
\[
     W\le (R^{-1}+2D^{-1})^{-1}=R(I-R)(I+R)^{-1}.
\]
Indeed, conjugate $W(R^{-1}+2D^{-1})W\le W$ by the positive square root of the middle factor. The same argument works for a complex family with Hermitian products. Restarting the scalar proof under any posterior at time $s$, with the remaining observation interval and the posterior mean subtracted, gives
\[
 \mathbb E_s\int_s^\beta\|H_u\|^2\,du
 \le \frac{D_s(f,f) C_s(f,f)}{D_s(f,f)+2 C_s(f,f)}.
\]
Use zero when the denominator vanishes. The conditional martingale property then also bounds $(\beta-s)\|H_s\|^2$ by this expression.

## Scalar optimization and sharpness

Set $L(s)=\mathbb E\|C_s(f,{\rm id})\|^2/v(s)$ where $v>0$, zero otherwise, $u=v/d$, $a(s)=\mathbb E\|H_s\|^2/d$. Conditional covariance positivity forces the cross vector to vanish when $v=0$. The integrated estimate gives $A=\int a\le r/(1+r)$. For each $b>0$,
\[
 -u'\le (2\sqrt{uL}+\sqrt a)^2\le (b+u)(4L+a/b).
\]
Consequently $4\int L\ge\log(1+u(0)/b)-A/b$. Set $b=1/2$ to obtain
\[
 4\int_0^\beta L(s)\,ds\ \ge\
 \log\frac{1+r}{1-r}-\frac{2r}{1+r}.
\]
This choice is optimal at the upper bound for $A$. At a given smaller positive $A<u(0)$, the optimizer is $b=u(0)A/(u(0)-A)$. The scalar differential inequality alone is saturated by $u=b t/(b-t)$, $t=\int_s^\beta a$, $L=u a/(4b^2)$.

Equality holds for a real centered Gaussian pair with marginal variance $\sigma^2$, covariance $r\sigma^2$, coupling $\beta=r/(\sigma^2(1-r^2))$ and $f(A)=A/\sigma$. In that case $D_s({\rm id},{\rm id})=\sigma^2(1-r)$ is constant, $G_s=(1/(\sigma^2(1+r))+2s)^{-1}$ and $C_s({\rm id},{\rm id})=(G_s-D_s({\rm id},{\rm id}))/2=L(s)$. Direct integration attains the bound. This comparison is in a larger Gaussian class.

For a nonconstant gauge-invariant $f$ on a Wilson spatial torus with distinct endpoints on every link and $0<r<1$, equality in the integrated estimate is impossible. It would imply equality in the final Cauchy–Schwarz bound using $g$, so $f(A)-f(B)$ would equal a deterministic multiple of $(A-B)^*X_\beta$ almost surely. Given almost every observation path the pair still has a density strictly positive relative to product Haar, and $X_\beta$ is fixed. Fixing such a path shows that $f$ is affine in the link matrices almost everywhere. Independent vertex gauge averaging makes every such invariant affine function constant since each single link has a Haar orbit. This gives strictness at fixed regulators only. A uniform physical estimate relative to the light cone does not follow from strictness at finite volume.
