# The cycle process at the spectral time scale

I verified work/wilson-resume/center-ratios.md SHA-256 8d9757d7120b57bac3a4ae553b86534e1b8e474b1ad03b19f501455c5f8b21ec, Stack+ d4fc6a7decc07926fdcb750c6f7507d5285b33ae846a47e0eca2e1f507bb9b72. Section 5 passes conditional on the low-subspace and operator bounds of §4. This review uses the requested $4\gamma<1$ in the preceding majority argument. I did not assume a gap in physical units.

Write $C_j=U e^{-jE_1 Q}U^*$, $E_z=1_{\{Y=z\}}$ and $u_z=\sqrt q E_z\psi$. The matrix $-Q$ is a conservative Markov generator even at $q=2$, where the two shifts coincide. Its exponential K is nonnegative stochastic and symmetric with uniform stationary vector. The integral operator $C_j$ is nonnegative, fixes $\psi$, and $E_z C_j E_w\psi=K_{zw}E_z\psi$ by $U^*E_w\psi=q^{-1/2}e_w$. Vector-by-vector, conditioning on a new label gives the normalized law of $\psi^2$ on that label, independently of the old within-label position. This proves the claimed reset description.

For a bounded signed test of a p-label word, telescope the kernels from the earliest interval onward. A term with its changing interval fixed has all preceding intervals comparison kernels and all subsequent intervals original powers. For any prefix $z_1,\dots,z_i$ the earlier propagated vector is
\[
  v_{z_1,\ldots,z_i}=
      \left(\prod_{\ell<i}K_\ell(z_\ell,z_{\ell+1})\right) E_{z_i}\psi.
\]
All scalars are nonnegative, and $\|E_{z_i}\psi\|=q^{-1/2}$. Summing the norms gives exactly $\sqrt q$, since repeatedly summing stochastic entries from the end gives q before that normalization. For each prefix the remaining signed suffix sum has absolute value at most $\psi$ pointwise: dominate by the all-one sum with the absolute value of the test bounded by one, then sum the partition of identity and use positivity and $P^j\psi=\psi$. The changing term is therefore bounded by $\sqrt q\|P^j-C_j\|$. Summing $p-1$ terms proves the total variation bound, with no cardinality factor growing exponentially in p. Time-dependent gaps at least m are allowed.

Take $0<\alpha<\min(c,d_0)/4$ after decreasing the uniform c in the spectral comparison. The integer $m=\lfloor e^{-\alpha L}/E_1\rfloor$ grows exponentially, $m E_1\sim e^{-\alpha L}$, and $mg$ grows exponentially. At most $C_T e^{\alpha L}$ samples on $[0,T]$ therefore give an exponentially small total variation error. A maximal coupling at those sample times, followed by disintegration of the continuous walk and true process, realizes the stated approximation. For the continuous-time cycle a fixed path almost surely has finitely many jumps, none at the endpoints and no coincident jumps. For all sufficiently fine meshes the sampled path then has one corresponding jump per jump, shifted by at most one mesh. Piecewise linear time changes aligning their positions prove almost sure $J_1$ convergence of that sampled walk.

For original unfiltered labels,
\[
   \Pr(Y_j=Y_0)= q^{-1}\sum_z\langle u_z,P^j u_z\rangle .
\]
The retained mass in the q low lines is $1-O(e^{-cL})$ for each normalized vector, and the corresponding energy upper bounds are $C_qE_1$. Positivity of the transfer as a quadratic form leaves a nonnegative complement for every integer j. Hence the right side is at least $1-C(jE_1+e^{-cL})$, including $j=0$. By stationarity this bounds the expected integrated discrepancy from the sampled version by $C_T(mE_1+e^{-cL})$. Markov and the coupling give convergence in distribution for the integrated distance, interpreted on measurable paths modulo almost-everywhere equality. At deterministic fixed times a finite union bound with the same probability estimate and continuity in probability of the cycle proves the stated finite-dimensional convergence separately. Integrated convergence alone would not establish those evaluations. No $J_1$ claim for the unfiltered labels is needed.

The exact script **ratios_process_check.py**, SHA-256 96827f1f8bb1611e547582f7bf0e6fc3a969959038a7dd7daa2f0e19e73404ab, enumerates 26,208 prefixes for $2\le q\le5$ and lengths through six. It verifies the sums by last label and the reset path probabilities after explicit within-label summation through length four. The probability calculations use rational arithmetic, including the empty product at length one.
