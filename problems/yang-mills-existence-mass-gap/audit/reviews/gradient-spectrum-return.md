# Double commutator and spatial gradient

**Verdict.** I verified the proposed proof at workspace-root packet `7dc656d5d7ccbd51840258a83a7fb7a478646192145daee470eb13b2d6affb1f`, SHA-256 `dbd6fe5b873c46c1cceaab54c2bdd63826afdb6d5fb57f1a0eb0b6552b53a645`. The argument passes under its cyclic local-net and unique-spatial-invariant hypotheses. The following derivation supplies an explicit constant of 52 for self-adjoint contractions in three spatial dimensions. For the projection difference one can take 26. The conditional application to detectors still needs the same representation and the stress hypotheses. The argument does not verify a Wilson vacuum fluctuation bound.

## Smoothing and locality

Use as smoothing density the convolution of the product of the uniform time interval $[-R/3,R/3]$ and the uniform spatial ball of radius $R/3$ with a nonnegative smooth probability supported in $\mathcal O_{R/4}$. The support is inside $\mathcal O_R$. The time derivative of the interval density has variation $3/R$. The derivative of the ball density in a unit coordinate direction has variation equal to twice its projected disk area divided by its volume, namely $9/(2R)$. Thus either derivative along the directions generating $K=H\pm P_i$ has $L^1$ norm at most $15/(2R)$ after the smoothing.

The orbit average $B$ of a self-adjoint local contraction $A$ belongs to $\mathcal A(\mathcal O_{2R})$ by covariance, isotony and weak closure. The translation orbit of $B$ is norm smooth by $L^1$ differentiation of the kernel. Its directional derivatives are still in that algebra by the support margin of the kernel. The cone gives $\|(U(z)-1)P_s\|\le s|z|_1$, so the cost of replacing the expectation of $A$ on a unit vector of energy at most $s$ is at most $2sR$. The vacuum expectation is unchanged.

For real compact smooth $g$ on $\mathbb R^3$, let $X=\int g(x)\alpha_x(B)\,d^3x$ and let
\[
 D=1280\pi R^2\|g\|_2^2 .
\]
For either $K$ above, $X$ has a norm-smooth orbit. It preserves $\operatorname{Dom} K$ by differentiating $U_K(t)X\psi=\alpha^K_t(X)U_K(t)\psi$ on that domain. Its commutator extends boundedly. The integrand of the nested commutator is zero beyond $4R$ by spacelike separation of the two translated double cones. The finite propagation here uses both the original locality and the locality of the smoothed derivative, which was obtained inside the same larger algebra. Consequently
\[
 \|[X,[K,X]]\|
    \le (15/R)\operatorname{vol}(B_{4R})\|g\|_2^2=D
\]
by convolution against the ball indicator. The statement only uses the bounded extension of $[K,X]$.

Since $X$ is bounded in the graph norm of $K$, $e^{-itX}$ preserves its domain by the exponential series. The twice differentiated scalar energy $F(t)=\langle e^{-itX}\psi,K e^{-itX}\psi\rangle$ has $|F''(t)|\le D$ everywhere, by unitary conjugation of the same bounded commutator. Nonnegativity on the whole line implies $|F'(0)|^2\le2 F(0) D$ by minimizing its quadratic upper bound. If $D=0$, use positivity of the affine function directly. Testing at $t=0$ alone would be insufficient. For example $K=\operatorname{diag}(0,1)$, $X=i\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $\psi=(1,1)/\sqrt2$ give $F''(0)=0$ with $|F'(0)|=1$.

## Fourier step

Subtract the two derivatives for $K=H\pm P_i$, divide by two and apply Jensen to the two square-root bounds. Their mean energy is $\langle H\rangle\le s$. For $f(x)=\langle\psi,\alpha_x(B)\psi\rangle$,
\[
             \left|\int g\,\partial_i f\right|\le\sqrt{2sD}.
\]
This proves $\|\nabla f\|_2\le\sqrt{7680\pi s}\,R$ by real $L^2$ duality. Only a sign depends on the momentum convention.

To justify the distributional Fourier support, approximate the spatial spectral resolution on $\psi$ by a finite partition of its ball of radius $s$, with one momentum representative from each occupied piece. The approximating orbit vectors converge in norm at each fixed translation and all have norm one. The corresponding matrix elements converge as tempered distributions by bounded convergence. They have only frequencies in the ball of radius $2s$ by taking differences. This avoids any assumption that the off-diagonal two-spectral-variable kernel is a finite measure.

For unitary Fourier normalization, invert $-i k\cdot\widehat{\nabla f}/|k|^2$ away from zero with an arbitrary value at zero. Its $L^1$ norm is finite by Cauchy–Schwarz and the support just proved. The inverse transform $u$ is continuous, vanishes at infinity, and satisfies
\[
 \|u\|_\infty\le(2\pi)^{-3/2}\sqrt{8\pi s}\,\|\nabla f\|_2
                =\frac{\sqrt s}{\pi}\|\nabla f\|_2 .
\]
The difference $f-u$ is a bounded polynomial because its Fourier transform is supported at zero. Thus it is constant. At $s=0$ use the invariant subspace directly. The dimension condition is genuine for this step. In spatial dimension two, $\widehat f_N=N^{-1}|k|^{-2}1_{\{e^{-N}\le|k|\le1\}}$ has $f_N(0)=1$ with unitary normalization but $\|\nabla f_N\|_2^2=2\pi/N$.

## Identification of the constant

The spatial translation averages of $\alpha_x(B)\Omega$ over growing balls converge in norm to the spatially invariant projection of $B\Omega$. By hypothesis this is the vacuum expectation times $\Omega$. In a strongly continuous positive-energy Poincaré representation, any positive-energy spectral vector at zero spatial momentum on a bounded interval separated from zero would be carried to orthogonal vectors by distinct sufficiently small boosts. This contradicts strong continuity at the identity. Exhaust positive energies by such intervals. At zero energy the cone and the simple vacuum finish the argument.

The averaged operators commute asymptotically in norm with every fixed bounded local element, since only a bounded spatial set can contribute to the commutator. Vacuum cyclicity then implies strong convergence to the same scalar on the entire space. In particular the spatial mean of $f$ equals the vacuum expectation, which identifies its constant part. Thus
\[
      \|P_s(A-\omega(A))P_s\|
              \le(2+\sqrt{7680/\pi})sR < 52sR .
\]
Use $2F-1$ for a projection $F$ to halve this constant. For $d>2$ one can recover the exponent $(d-1)/2$ without an additive smoothing error. On the compressed algebra the averaging map differs from the identity in norm by at most $2sR$, hence is invertible with norm at most two when $sR\le1/4$. Apply its inverse to the centered compression and use the trivial norm bound in the complementary range.

## Domain and sector qualifications

A net generated solely by a subfamily need not be cyclic on the full Wightman space. For example the even stress tensor of a free scalar does not create the odd sector. One sufficient route is a common smooth-domain locality result for all fields, plus the graph-core identification for every smeared field under consideration. For affiliated closures, a dense word orbit belongs to the closure of the bounded local orbit: induct on word length, approximating each left field by its bounded polar truncations on a vector in its domain. Alternatively the preceding proof only needs the scalar spatial mean on a dense set. If distant translates of $B$ commute with each compact field and its adjoint in the sense of preserving domains and intertwining the closures, then for compact local words $F,G$ and sufficiently distant $x$ one has
\[
 \langle F\Omega,\alpha_x(B)G\Omega\rangle
       =\langle G^*F\Omega,\alpha_x(B)\Omega\rangle .
\]
This identifies the mean weakly without cyclicity of the smaller bounded net.

A different route uses the cyclic subspace generated by the entire stress multiplet. It is Poincaré invariant. The local charge assumptions restrict there, and the prior Ward comparison $m\le M\le2m$ forces that subspace to be gapless when the full theory is gapless. This argument requires verifying compatibility of the restricted affiliation and smooth domains. In either formulation an upper bound for the same detector projection difference contradicts the amplified gapless alternatives at a sufficiently small fixed $d$, provided the detector's $V(s)=o(s^4)$ assumption holds.

## Sharpness and mean energy

For a massless free scalar choose real compactly supported smooth $f$ in $\mathcal O_1$ with nonzero integral, $f_R(x)=R^{-3} f(x/R)$ and $A=\sin\phi(f_R)$. With $v_R=\phi(f_R)\Omega$, the one-particle component of $A\Omega$ equals $e^{-\|v_R\|^2/2}v_R$ by the Weyl formula. Its vacuum mean is zero. The massless shell measure $d^3p/((2\pi)^3 2|p|)$ gives constant full norm for $v_R$ and $\|P_s v_R\|\asymp sR$ for small $sR$. Thus the exponent cannot be raised uniformly.

For a unit vector of finite mean energy $e$, decompose its nonvacuum part into $\psi_j$ on $[2^j/R,2^{j+1}/R)$, $j\in\mathbb Z$. In each matrix element with highest index $j$, group the lower indices and vacuum into one vector of norm at most one. The diagonal and both cross terms cost together at most $C\min(1,2^j)\|\psi_j\|$. The sum is at most $C'\sqrt{eR}$ by Cauchy–Schwarz since $\sum_j\min(1,2^j)^2 2^{-j}=3$. The vacuum-vacuum entry of the centered observable vanishes. For the mean-energy exponent, superposing the vacuum with a small multiple of a fixed visible unit vector at energy of order $1/R$ gives a matching square-root scale.

The related results of [Dybalski](https://arxiv.org/abs/0706.4049), [Longo](https://arxiv.org/abs/2409.14408) and [Hollands and Longo](https://arxiv.org/abs/2501.03849) concern respectively a phase-space criterion and localized or approximately localized state entropy bounds. They do not supply the proof above. This is a scoped prior-work check, not a claim of priority.

## Independent finite tests

Run `python3 -B work/dynamics-resume/gradient_spectrum_audit.py`, SHA-256 `99c0eee5ea6eaabd111f484fc8e7cdb045b016f18109ba38db8a8f0ef951c52c`. The two-sign derivative inequality passed for 480 exact finite-dimensional noncommuting energy pairs. The zero-time-only second derivative failed the explicit two-level check. The script also checks the scalar constants, dyadic weights and the small-energy massless shell slope with a Gaussian Fourier profile. A Gaussian is used only for that scalar numerical control, not as a compactly localized field.
