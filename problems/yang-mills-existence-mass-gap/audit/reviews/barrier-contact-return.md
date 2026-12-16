# Angular barrier contact and the real-axis transform

I verified the root Stack+ packet 5828e0ef089f6c5dc8ef3e2f147b94b3bafc699b5b3379a824abc169dfb43214 for work/crossed14/plan.md SHA-256 513cabfac9d71ba7180bb04edc5ee2118edc37fef9bdbdf22b872b8d2e845fec. The normal-family argument, contact derivative, kernel comparison and ordinary divided-difference formula pass. There is one sign correction in the arcsine transform. A uniform elementary bound below makes the stated strict upper test independent of this correction. I have not checked the full Bernstein certificate for the other polynomial.

## Normalization and contact

At each fixed $P$ use the common nominal gauge-grid factor tending to one. For complex time $r_j z$ the actual transfer exponent and the subtracted area must use that same factor. Taking the modulus and omitting the shift gives the real unshifted heat bound at the actual real length. The pressure monotonicity used to round the long spatial period acts on an unshifted positive transfer with all lengths on the grid. For a non-grid real exponent interpolate the normalized logarithm between neighboring admissible exponents before using this comparison. All changes of primitive basis at a fixed rational argument hold exactly for the common factor once its denominator divides the factorial. At fixed $P$ the late compact upper bounds suffice for normal-family extraction of the original holomorphic traces. Only the logarithmic moduli on those extracted functions are subsequently divided by the volume and barrier factor. A moving real argument can be approximated separately at each $P$ from below in normalized logarithmic value by rational arguments on that same limit. A zero needs no such lower approximation.

Writing $r=r_j$, $\lambda_j=(1+r/R_j)^{-1}$ and $B_j=1/r+1/R_j$, the ratio of weights at $r\rho$ and $r$ equals $(1-\lambda_j+\lambda_j/\rho)^\alpha$. Its tangent bound at one gives $1-\alpha\lambda_j+\alpha\lambda_j/\rho$. The normalization by $M_{R_j}B_j^\alpha$ leaves a contact height $aF(\theta)$ and real majorant $yF(\arctan(\nu/y))(1-\beta+\beta/\rho)/\rho$ as stated. When $y<\nu$ use the basis swap before applying the maximizing inequality; the angular factor is unchanged because $F(\pi/2-\theta)=F(\theta)$. The limiting positive $\nu$ prevents a small displacement from invalidating these caps at any fixed $y>\delta$. At a fold near the axis the remaining diagonal shift may have fallen below the allowed threshold. Keeping the original representation near $\pi/4$ and rotating only where the new component is large avoids that difficulty.

On each compact part of the closed upper quadrant strictly to the right of the half-plane boundary, the upper bounds along arbitrary varying points imply uniform upper bounds by contradiction and subsequence extraction. For the vertical side at $\Re z=\delta$, one can use the same estimates there by starting the holomorphic construction on $\Re z>\delta/2$. At the real diameter use the real bound itself, including points varying along the diameter. After passing to the $P$ limits for each $j$, one can diagonalize a sequence of such compact comparisons. For a direct proof compare on truncated quadrants and add $\epsilon\Re((z-\delta)^{1/2}+(z-\delta)^{-1/2})$ to the quadrantal majorant. This barrier dominates both circular truncations when the radii are chosen sufficiently small and large at fixed $\epsilon$. Take the upper limits for those fixed domains before decreasing $\epsilon$. No upper semicontinuous regularization of a real-line upper limit is required.

## Necessary derivative and sign

Put $A=(a-\delta)^2$. In the upper half-plane coordinate $(z-\delta)^2$ the real boundary function is $g(v)=C$ at $v<0$ and $g(v)=f(\delta+\sqrt v)$ at $v>0$. For its Poisson integral, the inward derivative at $A$ is
\[
   \frac1\pi\operatorname{PV}\int_{\mathbb R}
               \frac{g(v)-g(A)}{(v-A)^2}\,\dd v
       =\frac1\pi\operatorname{PV}\int_{\mathbb R}\frac{dg(v)}{v-A}.
\]
This follows by subtracting the local affine part symmetrically before taking the derivative. Integration by parts includes the jump $f(\delta)-C$ at zero. The square-root singularity of the derivative of $g$ at zero is integrable. The variable change at the smooth point $A$ preserves the principal value since the two omitted radii have ratio tending to one. Multiplication by $A\pi$ gives exactly $J_\delta(C,f)$. In the physical $z$ coordinate the derivative equals $2J_\delta(C,f)/(\pi(a-\delta))$.

If it is negative, the two reflected harmonic majorants have common value $f(a)$ and upper Taylor bound $f(a)+f'(a)\Re(z-a)-\epsilon|\Im z|+O(|z-a|^2)$ in a neighborhood. Smoothness follows by subtracting the local real-analytic harmonic continuation of the data and reflecting the zero boundary remainder. The circle centered at the limiting contact then has a strictly smaller average. Apply the submean inequality at the moving centers and take reverse Fatou with the fixed angular parametrization of those circles. The common upper bound makes this valid. The real affine term averages to zero. Thus the required sign is $J_\delta\ge0$.

For $A_0=1-\delta/a$, $K_\delta=(a-\delta)^2/((a-y)(a+y-2\delta))$ and $W=K_\delta-A_0K_0=(a-\delta)\delta/((a+y)(a+y-2\delta))$, integration by parts gives
\[
 J_\delta-A_0J_0-C+A_0
   =-A_0\int_0^\delta f(y)K'_0(y)\,\dd y
             +\int_\delta^\infty f(y) W'(y)\,\dd y\le0.
\]
The terms at $\delta$ cancel by $A_0 K_0(\delta)+W(\delta)=1$. Nonnegativity of $f$ suffices.

## Arcsine transform correction

For the proposed substitution $K_0=s+s(1-s)/(s-u^2)$. The ordinary term contributes $J(s)$ as in the plan, since $\int_0^1P(u^2)\,\dd u=1$. For the second term $f_1=g(u)\sqrt{1-u^2}/\nu$, one has $df_1=Q(u^2)\,\dd u/(\nu\sqrt{1-u^2})$. The integral of $df_1$ is zero by its endpoints. With the stated convention $D^*(Q,s)=\int(Q(s)-Q(u^2))/(s-u^2)\,d\mu^*$, the principal value of $\int Q(u^2)/(s-u^2)\,d\mu^*$ is **minus** $D^*$. Therefore the signed formula is
\[
                       L(s)=1+\frac{\pi s\sqrt{1-s}}2D^*(Q,s).
\]
Taking $g(u)=u$ gives $Q=1-2u^2$ and $L=1-\pi s\sqrt{1-s}$.

There is a shorter absolute upper bound. With $\theta=\arccos u$ the mode $g_n=u\cos(n\theta)$ has $Q_n=(n/4-1/2)\cos((n-2)\theta)-(n/4+1/2)\cos((n+2)\theta)$. The constant mode has $Q_0=-\cos(2\theta)$. For $k\ge1$,
\[
       D^*(T_{2k}(\sqrt{\cdot}),s)=2U_{k-1}(2s-1).
\]
Indeed $T_{2k}(u)=T_k(2u^2-1)$, and the arcsine means of $T_k$ on $[-1,1]$ vanish for $k>0$. Subtract the two evaluations of the Chebyshev recurrence, divide by their argument difference and average. The recurrence for the divided differences then agrees with the one on the right, initialized by zero and two. Since $|U_{k-1}(\cos2\theta)|\le1/\sin2\theta$, writing $c_j$ for the displayed coefficients times $10^{-6}$ and $c_0=1-\sum c_j$ gives
\[
     |L-1|\le\frac{\pi\sqrt s}{2}
                (c_0+\sum_{j\ge1}4j c_j)
           \le\frac{\pi}{2}\,1.167737 <1.836.
\]
This suffices for the proposed threshold.

Run python3 -IB work/infrared-resume/barrier_contact_check.py, SHA-256 cc25b7d6e0a4ad92d511624bb62791d3dcdcf2dfb57f70ddbd3d20dc4ca005f1. It checks 62 exact arcsine-transform and angular identities, 1,140 exact kernel comparisons and 97 constant-mode sign tests.
