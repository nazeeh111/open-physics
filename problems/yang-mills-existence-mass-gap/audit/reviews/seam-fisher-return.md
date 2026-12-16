# Asymmetric seam and conditional Fisher comparison

I verified Stack+ packet 49d3891d8976d4977acc29c1c389c32785e2b4593924eeb2b9e6497be17d73c9 in work/dynamics-resume. The source seam-curvature-plan.md has SHA-256 08a72c93017eef4a576f945f6c99d3244beb753fdc31381ae40d8bd17f344131. The asymmetric comparison, angular derivative normalization and pressure scaling pass.

## The cut

In the frame used by the inserted bridge let $z$ be the original bridge coordinate and $y$ its affine rescaling. In the integrated square-root kernel the change from the Gaussian reference to the law $\nu_t$ cancels upon integration, because each square root contributes half the density factor. Relative to raw Haar on the exterior slices this gives
\[
 B_0(r,r')=\frac{\psi(r)\psi(r')}{W(N)}
 \int \sqrt{A_v(r,z)C_v(r,z)A_v(r',z)C_v(r',z)}\,\nu_t(dz).
\]
Group the factors crossed in $r,r'$ when applying Cauchy–Schwarz. Each integral then composes the actual forward and remaining ground transitions to $K^N(r,r')/(\psi(r)\psi(r'))$. This argument would give a different power if one paired the two forward factors. Pointwise domination and positivity give the Hilbert–Schmidt bound. In the other direction the quadratic form against the square root marginal of $R$ dominates the squared affinity by Cauchy–Schwarz against the square root marginal of $Y$. Jensen bounds that squared affinity below by the exponential of minus mutual information. If the comparison is stated as equality with the raw symmetric seam, specify odd $N$ and $i=(N-1)/2$, so that the opposite seam midpoint has an actual raw slice at its antipode. The asymmetric inequality needs no parity restriction.

## Fisher information and curvature

At precision one the unit vector is the pointwise positive square root of the conditional density. Write it as $u$. The derivative of $u\otimes u$ in one coordinate has squared Hilbert–Schmidt norm $2\|u'\|^2$, since $\langle u,u'\rangle=0$. This is half the squared score averaged in that conditional density. The coordinate factor from $y=\sqrt{a_t}(z-\overline u)$ is $1/a_t$ after squaring. The terminal measure is the actual observed law, hence $c_v(1)=t(1-t)\mathcal J_v/(2\beta)$. The chosen density in $t$ integrates to one since $\int_\eta^{1-\eta}dt/[t(1-t)]=2\Lambda$. Averaging all $L$ intervals and applying Proposition 5.1 of *Wilson transfer energies, Euclidean gradients and thermal pressure* gives
\[
 \operatorname{Av}_v c_v(1)
 \le \frac{1}{4\beta L\Lambda}\int_m^{N-m}\mathcal J_v\,dv
 \le\frac{2D}{L\Lambda}.
\]
The reciprocal weight minimizes the worst pointwise multiplier given only the unweighted integral bound and that fixed trimmed interval.

For the curvature formula the derivative of the tilted normalization adds $\tfrac12\operatorname{Var}(a)$. The Hessian of the negative log density is $I/s-H$. Bochner therefore adds $\mathbb E\operatorname{tr}(HC)-c_v/s$ to the squared generator in expressing the squared Hessian. It leaves the single negative curvature term shown in the plan. After averaging and dropping the nonnegative terms one gets $(sc)' \ge-\lambda(s)sc(s)$, giving the upper bound from the endpoint by integrating toward smaller $s$.

## Limits

The discarded mass is bounded by a constant times $M h^{3+2\delta}$ because $\beta/(1+\beta)\le1$. Thus division by $P^3$ gives $O(h^{2\delta})$. If the coefficient of $D$ is bounded by $q$ in the successive upper limits, move the term $-qF(N)$ to the left before those limits. Choose $2m$ by rounding the target shorter physical period upward to an even number of steps, and apply monotonicity at that same cutoff. This gives a contraction factor at most $q/(1+q)$ uniformly in the indicated large times. For $\sigma=1/8$ the choice $q=2$ already satisfies $2/3<(7/8)^3$. The comparison keeps the original bare coupling. No estimate on $\lambda$ or a pressure exponent for the actual trajectory is obtained by this calculation.

Run python3 -IB work/trace-resume/seam_fisher_check.py, SHA-256 12db27e912e9270faf4cec0d8618830ef5537a510cf4cc91b74a716571685eb4. The controls check 252 cuts of positive two-state transfers, with 456 strict asymmetric entries, and 100 angular Fisher factors. The integer composition checks are rational and the square roots and logarithms are numerical.
