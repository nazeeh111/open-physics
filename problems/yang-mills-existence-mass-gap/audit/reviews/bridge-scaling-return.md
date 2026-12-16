# Temporal averaging in the heat bridge estimate

Stack+ packet 383bb920ac845b167cd5358ad3072c3ada3cf295988114cb6b8fd211d190b113 under work/trace-resume is verified. I audited bridge-fisher-plan.md SHA-256 aeb3947b4dc38644436a519525010aa919f797c50d078b278e229c981605a016. The stated central averaging, constants and scaling pass. The Poincaré estimate at the required scale for the tilted family is open. A sharpened projection bound and a failed stronger inequality follow below.

## Norms and derivatives

Take inner products on the product of the probability space and Lebesgue measure in $s$, using Hilbert–Schmidt norms for matrix derivatives. Conditional on $Y_s$, each $f_{v,s}(Z_v,Y_s)$ has mean $f_s(Y_s)$, and the same holds for its bridge average and $G_{s,Y_s}$. Set $e_v=f_{v,s}-f_s$. Then $\|e_v\|^2=2I(R;Z_v)$. A common predictor using $Z_u,Z_v$ gives the stated pairwise bound by the conditional information identity and the squared triangle inequality. For $Q$ decreasing the independent midpoint averages of $|Q(u)-Q(v)|$ cost at most $D/2$ by level sets. In particular the pairwise subtraction from $\|\overline e\|^2$ costs at most $2D$. Independent bridges cost at most $2D/L^2$ because $t(1-t)\le1/4$ and each interval has duration one.

After convolution, endpoint action by gauge matrices preserves the predictor, since the raw distant slice is untransformed under the independent gauges on the center slab. For each link, the spatial gradients from consecutive terms are adjoint isometries, followed by orthogonal tangent projections and addition with convex weights. This costs at most $\sum |w_{i,t}|^2$ after summing links. If $B_X$ denotes the infinitesimal vertex action at $X$, then $\|B_X\|^2\le 12$ by the valence count. The gauge generator term equals both $tB_Y^*w$ and $-(1-t)B_X^*w$ with $Y=g_i\cdot X_{i+1}$. The squared total factor at fixed fractional time is at most $c(t)=1+12\min(t^2,(1-t)^2)$. Its supremum is four. Cauchy–Schwarz in $t$ also permits its integral, two, in place of four, giving $E\le16\beta D/L^2$ as pointed out independently by another reviewer. No differentiation through the posterior draw of $Y_s$ occurs. The integrable derivative bound on the convolved predictor justifies the time integral and continuity at each fixed system.

## Sharpening by a common projection

In the same Hilbert space put
\[
  e_*=\mathbb E[R\mid Y_s,Z_m,Z_{N-m}]-f_s.
\]
Conditionally on the two endpoints the inner arc and outer arc are independent, including the bridge noises. Thus this is the predictor using the whole central slab. For every $v$ we have $\langle e_v,e_*\rangle=\|e_v\|^2$. Since $e_*$ is measurable using the raw slab and $Y_s$, the same pairing holds after averaging the auxiliary bridges. Set $H=L^{-1}\int I(R;Z_v)\,dv$. Then
\[
  \langle G_{s,Y_s}-f_s,e_*\rangle=2H,\qquad H\ge F(N).
\]
Given $R,Z_v$, the two disjoint arcs are independent and so are their two interior endpoints. Hence
\[
 I(R;Z_m,Z_{N-m}\mid Z_v)
 \le I(R;Z_m\mid Z_v)+I(R;Z_{N-m}\mid Z_v)
 \le 2Q(m)-Q(v)-Q(N-v)\le 2D.
\]
Consequently $\|e_*\|^2\le 2H+4D$. Cauchy–Schwarz yields
\[
 V\ge\frac{2H^2}{H+2D}\ge\frac{2F(N)^2}{F(N)+2D}.
\]
Use zero on the right when both quantities vanish. With the integrated gradient constant this gives
\[
    F(N)^2\le (8\beta C/L^2)D\,(F(N)+2D).
\]
For $r=F(N)/F(N-L)$ and nonzero denominator this is $r^2\le(8\beta C/L^2)(1-r)(2-r)$. The original linear estimate can also be retained when stronger.

A pointwise replacement of $2D$ by $D$ in the conditional-information step fails already for a strictly positive symmetric two-state transfer. Take the uniform stationary chain on signs with $A_j(x,y)=1+2^{-j}xy$, $N=10,m=1,v=5$. By symmetry fix $R=1$ for the integral, write $x=Z_1$, $z=Z_5$, $y=Z_9$, and put $a=1/2,b=1/16,w=1+a^2b^2$. Its weight is $(1+ax)(1+ay)(1+bxz)(1+byz)/(8w)$. The endpoint conditional information is the mean logarithm of
\[
   \frac{(1+ax)(1+ay)w}{(1+abz)^2(1+a^2xy)}.
\]
This lies strictly between $1.02D$ and $1.03D$ where $D=\log((1+a^2)/w)$. This refutes the elementary transfer bound and does not settle an estimate using extra Wilson structure.

## Physical scales

All shorter periods use the same spatial Wilson system and inverse coupling. Rounding $L$ to the parity of $N$ changes $hL$ by at most $h$. Monotonicity of the trace at each mesh allows a one-sided choice of shorter grid time before the cutoff and volume limits. At fixed $\ell=hL$ the coefficient in the strengthened comparison is $8\beta h^2 C/\ell^2$. A finite bound for $\beta h^2 C$ gives geometric contraction with any fixed positive physical decrement and hence exponential decay in physical time. Alternatively with $hL/T\to\sigma\in(0,1)$, set $r_0=(1-\sigma)^3$. A sufficient strict inequality for the cubic comparison is
\[
 \limsup \beta h^2 C/T^2
 < \frac{\sigma^2r_0^2}{8(1-r_0)(2-r_0)}
\]
with the same ordered limits. The ratio map on the right-hand side of $r^2/((1-r)(2-r))\le 8\beta C/L^2$ is inverted on $[0,1)$. A uniform strict inequality allows any exponent slightly above three by continuity. Finite pressure at the starting temperature and uniformity along the actual extraction are needed. These estimates contain no stochastic identification with the physical time evolution.

I tested the constants using work/infrared-resume/bridge_scaling_check.py. The standard-library script verifies the strict counterexample by rational logarithm enclosures, 4,851 convex endpoint weights and 3,072 parity and cubic-scale comparisons.

## Ground cylinder and diagonal control

Supplemental packet bd5dd05cabbb98dd02ce39f00ee4f9159dfc5b1cedc7db400e7d2b7069d75f4f verified, including bridge-spectrum-plan.md SHA-256 e9df0891f6782f8353a5d7ce2cdb8857fc6da04cec19e62feb37f89348a285f1 and bridge-sharper.md SHA-256 2550f1b073ae7da3b7cbc1d2a2e305ac29cd9e0a89b5bdab1684a684c014c57d. Both pass. At $\sigma=1/8$ the threshold above is $117649/(512\cdot169\cdot681)>1/512$.

For the negative lag $-j$, $j\ge1$, the past observation $f(X_{-j})$ and $f(X_0)$ are conditionally independent given the intervening bridge point. Conditional prediction on the earlier side, followed by expectation against the future, therefore gives the unaltered $\Lambda^j$. For nonnegative lag $j$ the formula is $\Lambda^j B_t$ in the specified order by reversibility, with $B_t$ generally nondiagonal. The Fourier sums give the stated covariance. For a fixed finite selected subspace the Perron remainder between two bounded outer kernels is uniformly exponentially summable in the distance. This controls both ends of the Fourier sum, and adjacent bonds converge directly. Center each zero-frequency sum by its mean. The smoothed tests are in one bond class, and the change in temporal frequency does not alter their real-space support.

There is a direct diagonal calculation. At a scalar eigenvalue $\lambda$ put $z=e^{i\theta}$ and $k=\bar z\lambda(1-z\lambda)/(1-\bar z\lambda)$. Use
\[
 W_0=\frac{\lambda\operatorname{sinc}\theta}{1-z\lambda},
 \qquad W_t=e^{2i\theta t}W_0+t e^{i\theta t}\operatorname{sinc}(\theta t).
\]
Then $W'_t=1+2i\theta W_t$ and $W_1=(z/\lambda)W_0$. In matrix form the endpoint difference $W_1^*\Lambda^2W_1-W_0^*W_0$ vanishes. Integrating the derivative of $W_t^*B_tW_t$ eliminates the whole interior $B_t$ term by skew cancellation, with no commutation hypothesis. Since $k(W_1-W_0)=\lambda\operatorname{sinc}\theta$ is real, the remaining contribution is
\[
 2\operatorname{Re}\int_0^1 kW_t\,dt
 =2\operatorname{Re}\frac{k(W_1-W_0-1)}{2i\theta}
 =-\frac{\operatorname{Im}k}{\theta}.
\]
This gives exactly $Y$ and extends continuously through zero. The mixed form is bounded below uniformly on the fixed unit sphere. Hence the tests stay independent on sufficiently long periodic systems, and the Cauchy–Schwarz and minmax steps apply to the stated generator when $\eta>0$. At $\eta=0$ the test-space qualification is necessary.

For the harmonic chain the ground transform is a Gaussian stationary autoregression with covariance proportional to $\lambda^{|j|}$, where the characteristic root solves $\lambda+\lambda^{-1}=2+m^2$. Its linear additive zero-frequency mode has gradient quotient $\beta m^2$ and achieves the Gaussian Poincaré constant by diagonalizing the finite periodic precision matrix. At nonzero $\theta$ the linear quotient is $\beta(m^2+2-2\cos\theta)$, strictly smaller than the comparison by the factor $\operatorname{sinc}\theta$. Sharpness is therefore only claimed at zero frequency, in this wider Gaussian class. No matching of the selected theory follows automatically from the cylinder test.

The standard-library control work/infrared-resume/bridge_spectrum_check.py checks the exact scale threshold and 696 scalar covariance and endpoint identities, with 48 sharp zero-frequency cases and 648 strict nonzero-frequency cases.

## Manuscript confirmation

Packet b831dbd558a4458f8163a2c4495f5632cf73ce94a471966cce90995a56cbc8e2 under work/trace-resume verifies bridge-fisher.tex SHA-256 31f9de55e668629c1aed178511c0f946bcaf00c5ae52a9f5d8c95139f8b6565d. Sections 3, 4 and 7 pass. The endpoint identity includes the factor $\Lambda$ in $J_z(W_1-W_0)$. The frequency count is taken at fixed spatial regulators before the small-spacing expansion. The band test uses compact support in the open set and a total family with matching joint spectral measures. Lorentz invariance then reaches the open momentum band from every nonzero null or sufficiently light timelike point. At positive spatial momentum the Perron level cannot occur. The same-support phase extension uses nonnegative test functions and continuity. The Gaussian variance matches the normalization of the kinetic Hessian. For the thermal corollary, ceiling the even shorter period bounds its pressure above by that of the floor convention. The coefficient $B(T,7T/8)\le T^2/512$ gives $R(1)=2/3<(7/8)^3$, as required. No uniformity in the ground-cylinder period was introduced across the physical limits.
