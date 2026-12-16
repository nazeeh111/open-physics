# Correcting the pressure majorant and realizing it by polynomials

I verified packet d07647285b91d960600c59f4ae7fb147066655a92f4d9a84a788e6a3fba7ec56 in work/infrared-resume, subsound-plan.md SHA-256 3d26e153b5fb68b3f24ddb05203dde35464d59047001d92e0f5f336619c643b3. The first displayed Laplacian in that plan is incorrect. The extension below fixes the issue and gives a stronger example at exponent $1/8$. The polynomial realization works with the indicated cutoff and two approximation scales.

## Differential test

Let $\lambda=t^2/(t^2+b^2)$, $w=y^2/(t^2+y^2)$, $q=\lambda^{(1+a)/2}$, $A=a(1+a)$. For a monomial $t^{-a}\lambda^\sigma(1-w)^k$ write $D=-a+2\sigma(1-\lambda)$. Direct differentiation gives its Laplacian multiplied by $t^{2+a}$ as
\[
  \lambda^\sigma(1-w)^k
   \left[D^2-D-4\sigma\lambda(1-\lambda)
          +4kwD+2k(2kw-1)\right].
\]
For example the radial-logarithmic derivative of $t^{-a}\lambda^\sigma$ in $t$ is $D$, and its next logarithmic derivative is $-4\sigma\lambda(1-\lambda)$. The remaining factor is just the $2k$-power of the cosine of the polar angle in the right half-plane.

For the original $a=1/6,k=1$ test the displayed expression for $36t^{2+a}\Delta U$ lacks $-7q(1-w)$. At $b=y=0$ the proposed value 14 is twice the true value. With the correction the Laplacian is negative at $\lambda=(49/50)^{12},w=0$. The later proposal with $a=1/3,k=4/3$ is valid.

A separate repair is to take
\[
 U=t^{-a}\{1-(1-q)(1-w)^k(1-q^{1/2}w)\},
 \qquad a=1/8,\quad k=4/5 .
\]
With $u=\lambda^{1/32}, r=(1-w)^{1/5}$, the bracket is exactly
$1-(1-u^{18})r^4(1-u^9+u^9r^5)$. It lies between $q$ and 1 and takes the first value on the real axis. The displayed differentiation rule gives an ordinary polynomial in $u,r$ of bidegree $(91,14)$. The lower bound $t^{2+a}\Delta U>1/200$ on $[0,1]^2$ follows from the following exact certificate. Subtract $1/200$ and convert to Bernstein coefficients in degrees $(91,14)$ using $x^i=\sum_j \binom{j}{i}\binom{n}{i}^{-1}B_j^n(x)$. Accept any rectangle whose entire coefficient array is strictly positive. Otherwise bisect by de Casteljau at half distance, starting with $r$ and alternating axes at each depth. The 16 terminal rectangles are all accepted by depth 14. No inference from a numerical minimum is needed.

The same computation verifies $a=1/6$ with the multiplier $(1-w)(1-qw)$ and lower bound $1/100$, and $a=1/3$ with the unmodified multiplier $(1-w)^{4/3}$ and lower bound $1/20$. Run python3 -IB work/trace-resume/subsound_majorant_check.py, SHA-256 d13ee94ad74c326572fd1c351e4c75c561e140d79e599280c2a27d0ae456ae54. For a smooth cutoff on $|y|\asymp R$ the additional terms in the normalized Laplacian are $O(B^2/R^2)$ uniformly for $b\le B$, because $t^2(1-q)\le C b^2$ and the $y$ derivative of the modified multiplier is $O(1/R)$ there. The smooth periodic extension stays subharmonic for $R$ large.

## Real polynomial approximation

In the punctured disk the function is well-defined by the imaginary period. The bounded continuous extension at zero is subharmonic since the limiting value is zero. A maximum against a small positive constant and then radial regularization on a slightly smaller disk give a smooth, real-conjugation invariant approximation on the desired annulus. The Riesz decomposition can be made on a larger disk than the one in which the approximation is needed; the resulting harmonic part has a holomorphic primitive in the sense of a harmonic conjugate on this disk, normalized real on the real segment.

For clarity in the source discretization, fix a small vertical displacement $\epsilon$, then cells of diameter $o(\epsilon)$ and use truncation radius $\sqrt\epsilon$ in the *upper* estimate. The continuous potential error of upper truncation is $O(\epsilon)$ times a bound on the source density, by integrating the logarithm in a two-dimensional disk. The discrete motion and quadrature errors for the truncated kernel are $O(\sqrt\epsilon)$ on a fixed disk. For the *lower* estimate on the real line, shifting every point upwards by $\epsilon$ in the upper half-plane and downwards in the lower half-plane only increases distances there. The shifted logarithm has Lipschitz constant at most $1/\epsilon$ on each half-plane, so the cells can be replaced by representatives. Rounding the resulting positive masses to multiples of $1/V$ costs at most $O(\#\mathrm{cells}\,|\log\epsilon|/V)$ on that line and in the upper truncated estimate. These bounds avoid making the rounding argument at a logarithmic singularity. Conjugate pairs of roots give strictly positive products on the real axis.

The Taylor polynomial of the exponential of half the complex harmonic term times $V$ has degree $O(V)$ for fixed domains and any prescribed exponentially small absolute error. This follows from Cauchy estimates on the larger disk. Take the error and the additional positive constant after squaring exponentially smaller than the minimum modulus on the approximation disk. This makes the logarithmic upper and real lower errors uniformly small, and the real polynomial factor is positive everywhere. The constants need not be uniform over later stages of the diagonal choice.

The replacement at the zero group element by coefficientwise absolute sums majorizes each desired coefficient and guarantees nonnegative real Fourier multiplicities by reflection symmetry. The Cauchy estimate on each circle of fixed positive time bounds this new trace from above with loss at most the logarithm of the number of shifts and powers, divided by $V$. The $b=0$ polynomial gives the lower bound. Symmetric rounding and adding the stated trivial multiplicities keeps all real traces positive with uniform additive errors polynomial in those cardinalities. Taking stages sufficiently slowly makes their logarithms negligible. The energy shift and vacuum addition preserve the compact real limits. These constructions concern finite transfer spectra and signed character traces; they do not supply a Wilson law or a spacetime cone condition.

## New polynomial and cone test

I checked work/infrared-resume/subsound_check.py at SHA-256 3be708064fd4beaf8dfa17ac2ae246b7af7f34b25d326d18a7c508a0a634299a. Its polynomial expansion has the correct upper face and its scaled Laplacian agrees monomial by monomial with the formula above. I reran the exact Bernstein certificate for exponent $1/17$, obtaining degree $(67,11)$, 298 terminal patches and maximum depth 15 for the positive lower bound $1/10000$. Nonnegative coefficients of its auxiliary Bernstein polynomial prove the upper cap. Some exceed one, so the real-segment equality and upper cap should be used without assuming an additional pointwise lower bound off the real axis.

For cone-curve.md, packet b23f6b7bf47f562dfcb0feab7578f77cf9f479177b36ae59e408a97ff8959371 in work/infrared-resume, SHA-256 0a377dbc3380f2c85f1644fc4f1663fa0fa7e734c6622f73ca1eba485dba07f5, the comparison works with the following sign correction. Write $G_\sigma(z)=Z(T\tau(z),\sigma T\xi(z))$ with $\sigma=\pm1$. On the entire real boundary $\tau(-y)=\overline{\tau(y)}$ and $\xi(-y)=-\xi(y)$. Consequently $G_\sigma(-y)=\overline{G_\sigma(y)}$ for each fixed sign. The two signs need not have equal modulus for $y>1$ where $\tau$ is complex. Averaging over the two real arguments alone does not cancel the normal derivatives. One can average the logarithms over both sign choices or choose the sign at each finite system for which $-\sigma Te\langle P\rangle_T\ge0$. The latter is the inward derivative of the log modulus at the origin, and the radial and spectral upper estimates hold for either sign.

The square-root branch has $\operatorname{Re} R\ge |\operatorname{Im}z|$. The real part of $h(R)$ is at least $1/30$, by $|\tfrac12+R|\ge\tfrac12$ and the elementary real-part estimate on the reciprocal. Thus the cone and the convergent trace at $T/30$ supply the analytic bound and boundary continuity by dominated convergence. A lower truncation in the subharmonic Poisson inequality may be removed before sending the imaginary height to zero. Near zero use evenness of the boundary logarithm separately for each sign and nonvanishing at the origin. Away from zero take upper Fatou with the bounded trace cap, and then use the common quadratic estimate from the finite log trace at the smaller real times for passage to the normalized limits. Convexity of the finite traces passes to their finite upper envelope by the limsup inequality. The record choice of $T$ therefore gives the desired upper bounds simultaneously over $[T/30,T]$. On the inner curve the D expression is increasing in $z_0$ because $h$ is positive and increasing, and at $z_0=1$ it is one. On the outer real boundary the new cap is the real part of $\tau$ regardless of the sign.

I checked the substitutions and the decreasing divided difference used in cone_curve_check.py at SHA-256 743253358770fab3d8413d94f5e6b960752a30834846b0ad3a1365ca22c7e97c. The lower and upper endpoints for $T=(1-t)/x^2$ go in the required opposite directions in the two factors. The value of $(1-D)/x^2$ is nonnegative, and the sign-aware prefactor $(1-x^2)/2$ is applied after the upper bound on the bracket. The first 256 bins give the exact upper bound
\[
 \frac{-1157081092719007453748022+1136224682868781891266965}
      {4835703278458516698824704}<-1/250.
\]
This proves the contradiction with the corrected sign or sign average. No gap implication follows just from the power exponent.

## Full analytic text

The linked packet 7b108f15adcadd8a5ce739f407be974adaa719ee9ed8d0a450dc1509fe5abcf8 verified its stored integrity but reported a source change. I checked the actual Sections 2–4 of work/infrared-resume/shifted-spectra.tex at SHA-256 2476746a93ef0fa65fdb69a2209bf3e85b5d689212441201fd82f79250ba9bc3. The corrected single-sign argument, the two sums rounded upward at $2^{-74}$, the exponent $1/17$ coefficient table and the Bernstein recursion agree with the preceding checks. The choice of a favorable sign for each finite system is valid independently of the subsequence realizing the unshifted trace; on the inner interval the two moduli agree and the outer bound is sign independent. The polynomial approximation now explicitly uses the $\gamma^2$ cell diameter, $\gamma$ displacement and $\sqrt\gamma$ upper truncation. This proves the required two one-sided estimates. The Cauchy bound for individual coefficients is then valid on every indicated circle. These sections pass at the stated current source hash.
