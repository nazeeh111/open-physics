# Detector amplification and analytic continuation audit

**Verdict.** Sections 1–3 of the manuscript with SHA-256 `3e759838e583afa5a71423ab2e6fe0a310a95298170376c3f83c59f381c32611` pass, with the stress applications in Section 1 subject to their later stated hypotheses and proofs. I verified Stack+ packet `38f77d3768c74c0ea8a4e5ed21301144c89ae54665e73b7f334c27b4d4b8e85e` current in the specified project. My assignment covers the positive-energy amplification, retention estimate and translation representation example. It does not certify the subsequent field domain, local affiliation, spectral noise or entropy inputs for a reconstructed gauge theory.

## Product discs

The Cayley maps give Poisson density $v_j/(\pi((x-t_j)^2+v_j^2))$ on each real axis. The regularized logarithm is bounded below by $\log(\lambda/(1+\lambda))$ and above by zero. Thus radial passage to the boundary is valid at fixed rotations, ignoring the finitely many exceptional angles. Choosing the first arc of minimum length, the difference arc $D_j-D_1$ has length at most $\min(1,p_1+p_j)\le2p_j$. Given the first angle in $D_1$, each target angle in $D_j$ has its unique displacement modulo one in the chosen difference arc, up to endpoints. The density on the arcs is therefore the stated constant. This also handles wrapping arcs. After the Poisson change of variables and restriction to the real product the lower density relative to normalized Lebesgue is
\[
     q_1\prod_{j>1}\frac{q_j}{2p_j}
          =2^{1-k}\min_j p_j\prod_j\frac{q_j}{p_j}.
\]
Discarding the remaining nonpositive log integral preserves the upper estimate. Jensen and then $\lambda\downarrow0$ yield the result, including zero average by the same limit. Since $p_j\le9 q_j$ for $u\le v_j$, the lower bound on the exponent is uniform. Using product Poisson measures instead would generally lose all but the product of the small arc sizes.

## State and retention

The four directions are linearly independent, future causal and sum to $4e_0$. The zeroth is null, which causes no problem for the joint nonnegative generators on the open product of half-planes. At real $x$ the pointwise estimate uses $A^2\le A$. The cube must be centered at $W^{-1}y$ in the integration variables, as it is in the proof. Its average is exactly the shift by $y/s$. The target point with all coordinates $(t+ih)/4$ has imaginary parts at least the averaging half-width. The estimate of the least $q_j$ and taking square roots give the displayed operator bound.

With $h=c\sqrt{rL}$ the exponent for the complementary projection at $|y|_1\le h$ is at least $c_1h/(4c^2)$ in magnitude. The projection below $2s$ of the damped vector has norm at least $e^{-h}p$ by testing the lower spectral part on the original vector. The higher tail costs at most $e^{-2h}$. Dividing gives the claimed common-vector bound and the ordered product follows by telescoping. The condition $e^{-h}\le p/2$ is useful for a nontrivial estimate but is not needed for existence of the vector.

For retention, $\langle A\psi,Z A\psi\rangle\ge\|ZA\psi\|^2$ and $\|ZA\psi\|\ge p$. Hence Cauchy–Schwarz for the form of $A$ gives a normalized response at least $p$. The compact smooth cutoff has the specified open upper endpoint, and its transform after multiplication by the exponential is rapidly decreasing. Using its absolute value as an integrable majorant is legitimate. The $o(\sqrt{rL})$ assertion follows by pointwise decay with the largest allowed displacement and dominated convergence for fixed $\kappa$. No choice can depend on an individual translation once the testing region has been specified.

## Sharpness and scope

On the forward null ray the inner product is $2/(2-i(v-t))$. Substituting $b(t)=(t-R)/(t-R+2i)$ gives the exact rank-one Gram defect in the text, with conjugation in the first argument. It controls the norm on finite linear combinations and shows that zero relations are preserved. Iteration of the adjoint has overlap $(1+4/R_n^2)^{-n/2}$ in magnitude, approaching one for $R_n/\sqrt n\to\infty$. On the shifted averaging support, the phase parameter differs from $R_n$ by at most $1/4$ because the four nonnegative coefficients sum to four. Thus $|b|^2\le1/65$ and the shifted projection on the approximate vector is small in squared norm by the factor $e^{n/2}65^{-n}$. Contractivity gives the same vanishing statement on the original vector. The vacuum summand contributes at most $e^{-n}$ to the original effect. This rules out retaining a fixed response to that effect while testing the specified projections at super-square-root displacements. It makes no assertion of locality, a Poincaré representation, or the failure of another choice of detector.

## Independent arithmetic controls

Run `python3 -B work/dynamics-resume/detector_disc_audit.py` (SHA-256 `d6ee4c9ae1e53ee92ea44a58b28f8427c2556d2d8e7cfb4e36b1b66a5d334f93`). All 2,197 exact rational complex kernel identities passed and the opposite sign failed in 2,086 cases. The script also checked 3,064 finite difference-arc coverings, including wrapping cases, and 96 Poisson weights. These finite diagnostics are separate from the analytic proof.
