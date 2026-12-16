# Uniform adjoint lower estimate for the quantum model

I verified work/wilson-resume/neutral-lower.md, SHA-256 35186cc5461b16b86767c358c6a07d72478ca426f12ca8a2872119fef1db4635, Stack+ 174e76827044f130d7eac51230ca18aaea59a84031a83d085f496dd44c203b6f. The proposed estimates pass. Keeping the complete compact sector in the reduced model also gives the lower bound $\exp(-C\sqrt J M)$ in the model with adjoint coordinates, uniformly for $J\ge4$ with the fixed group, dimension and short period in the packet.

## Verification

For $u=P_{t-s}f$ the first derivative along a geodesic in the log argument is
\[
 -\tfrac12 P_s|\nabla\log u|^2+
           \langle \dot\gamma,\nabla P_s\log u\rangle.
\]
The second derivative used in the packet, meaning the first derivative of $\log P_s(u^2)(\gamma(s))$, has numerator $P_s|\nabla u|^2+2\langle\dot\gamma,P_s(u\nabla u)\rangle$ and denominator $P_s u^2$. Commutation of the invariant frame with the bi-invariant heat justifies the derivatives. Completing the square gives the stated exponents. In the entropy argument $\int p_t(y,z)\log p_t(y,z)\,dz\ge0$ because Haar has mass one. These heat bounds tensor over the links. The compact semigroup lower bound and determinant identity follow with the indicated exponent. For complex excited vectors use the absolute square as written, since the kernel and ground state are real.

In the original reduced operator the Fourier derivative energies commute with constant translations of $p$ at each prescribed neighbor. The coordinate frame may depend on $U$ but the convolution does not. Jensen or Cauchy bounds each squared derivative of the root density after convolution by the corresponding average of squared derivatives. The mass potential adds one Gaussian second moment per affected site. Differentiating the Gaussian kernel rather than the original density gives the Fisher bound $\dim G/4$ for each new ordinary neighbor gradient. The derivative on a loop has two summands at the same vertex and remains bounded by four times its ordinary gradient cost. The regularization on the zero set can be $\sqrt{\rho+\epsilon^2}-\epsilon$ with lower semicontinuity. The inverse Fourier transform has the required $u$ derivatives and finite covariant multiplication energies by Plancherel. Radial $u$ truncation controls the kinetic tails and compact-chart mollification restores a smooth form core. Isolated vertices in the reduced graph cause no problem.

The first-moment and multiplier argument in the packet yields the second moment $O((1+J)^2)$ at every site. At time one the total expected squared norm along a Euclidean bridge from $u$ to $u'$ is bounded by $C(|u|^2+|u'|^2+M)$ using linear interpolation and variance $s(1-s)$ per coordinate. This is enough for Jensen since each covariant interaction is bounded by the sum of its two endpoint squares. The compressed determinant on $\Omega$ is at least $1/2$ after the factor $1/2$ by the two mass bounds and orthogonality on the full space.

## Stronger comparison retaining the compact variables

Delete only $u_v$ and all covariant edge potentials incident to $v$, leaving **every compact link and every Wilson plaquette**. Choose one incident edge $e$. Write $E_{\rm r}(t)$ for the infimum of the reduced scalar Hamiltonian with the coefficient of its link kinetic $T_e=-\Delta_e/2$ changed from $1$ to $t$, $0\le t\le1$. Use the common smooth core, including at $t=0$. The Gaussian density construction already verified shows
\[
          E_0\le E_{\rm r}(1)+C .
\]
Indeed no Wilson cost needs to be restored. The trial smoothing in $p$ leaves that entire compact expectation unchanged. Restore the covariant edges and the $v$ variable as in the original proof. Gauge invariance of a trial is unnecessary for the scalar infimum.

Next,
\[
          E_{\rm r}(1)\le E_{\rm r}(0)+C\sqrt J .
\]
On a reduced near-minimizer at $t=0$ smooth its squared modulus only in $U_e$ by left translations distributed with a smooth even probability bump of radius $\tau=J^{-1/4}$. One may take the square of a fixed radial smooth compactly supported bump in normal coordinates, rescale and normalize in Haar. Its root has gradient squared integral $O(\tau^{-2})$. The positive square root of the smoothed density has kinetic $O(\tau^{-2})$ on that link by the same Fisher argument as before. All other derivative energies decrease, and every retained covariant interaction is independent of $U_e$. Each affected Wilson term has uniformly bounded second derivative in $U_e$ before multiplying by $J$, including repeated occurrences of the same link. Symmetry of the bump kills the first-order term, giving cost $O(J\tau^2)$. The number of those plaquettes is bounded independently of $M$. These estimates prove the claim.

The infimum of affine forms is concave. Hence
\[
 E_{\rm r}(1)-E_{\rm r}(1-\delta)
        \le\delta(E_{\rm r}(1)-E_{\rm r}(0))\le C\delta\sqrt J .
\]
In the full Hamiltonian keep the fraction $\delta T_e$ together with its covariant potential. At fixed adjoint coordinates, scaling both endpoint vectors by $1/\sqrt\delta$ in the frozen oscillator inequality of neutral-volume.md yields
\[
 \delta T_e+\tfrac12|u_s-\operatorname{Ad}(U_e)u_t|^2
          \ge c\sqrt\delta\,|u_v|-C\delta.
\]
A nonzero derivative needed in that inequality is available near every zero of the normalized potential because at a zero the two vectors have equal nonzero length and the Lie algebra is centerless. This applies also when $s=t$. All other discarded terms are nonnegative. Taking $\delta=J^{-1/2}$ gives the uniform form estimate
\[
                   H-E_0\ge c J^{-1/4}|u_v|-C.
\]
For an eigenfunction within one unit of the bottom, the first moment is therefore $O(J^{1/4})$. Use $g=\min((1+|u_v|^2)^{1/4},L)$ in the eigenfunction identity. Its gradient is uniformly bounded and $\|gf\|^2\le1+\int |u_v||f|^2$. Let $L\to\infty$. The estimate gives $\int |u_v|^2 |f|^2\le C\sqrt J$. Use $\Omega=\{\sum |u_v|^2\le C_1\sqrt J M\}$ with a sufficiently large fixed $C_1$. The ground state and a normalized such eigenfunction both have mass at least $3/4$ there.

Write $T^c_b$ for the heat kernel of the pure compact model normalized by its own ground $E_c$. Its normalized ground $\psi_c$ has supremum at most $\exp(C\sqrt J M)$. At time $b_0=J^{-1/2}$ the kernel is bounded below everywhere by $\exp(-C\sqrt J M)$. This lower bound with a different absolute constant extends to time one since
\[
 \langle1,T^c_{1-2b_0}1\rangle
    \ge\|\psi_c\|_\infty^{-2}
         \langle\psi_c,T^c_{1-2b_0}\psi_c\rangle
    =\|\psi_c\|_\infty^{-2}.
\]
Use two outer kernels of length $b_0$ and positivity. No direct time-one estimate of the Wilson action by $CJ M$ is needed.

For the full time-one kernel the covariant potential is at most $C\sum_v |u_v|^2$ on every compact path. Use this bound before integrating the two independent bridge families in Feynman–Kac. The compact factor is then bounded below by the preceding time-one estimate, as $E_0\ge E_c$. The free Euclidean heat density on $\Omega\times\Omega$ is at least $\exp(-C\sqrt J M)$. Jensen and the explicit bridge moment above give a further cost at most $C\sqrt J M$ in the logarithm. Thus the full normalized kernel is at least $\exp(-C\sqrt J M)$ on this set. Free heat domination at the shorter time $b_0$ bounds the full normalized ground's supremum by $\exp(C\sqrt J M)$ using $E_0\le C\sqrt J M$ and the Euclidean factor $(4\pi b_0)^{-O(M)}$. The determinant identity on $\Omega\times\Omega$ proves
\[
               E_1-E_0\ge \exp(-C\sqrt J M).
\]
This matches the compact model's lower exponent. The available upper exponent in the companion obstruction is $J^{1/4}M$. The distinction in powers of $J$ remains.
