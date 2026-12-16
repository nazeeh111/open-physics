# Horizontal angular comparison

I verified Stack+ packet a8bc92b71cb7cd939e9354d18d3b8b72a4b252a9eaddfc03bda039444a94c986 at work/infrared-resume against temporal-plan.md SHA-256 04422b6e4b2b13e5bba20f5ea36c39848703acde76eb783d3e7d6faf8c017f7f. Section I passes for the stated paired bridge. I checked the convention in work/channel14/spatial-dirichlet.tex for the conditional expectation, Brownian variance and optimizer.

## Derivatives and residual

Use the paired ambient space in the start frames on each bond. A left variation of the advancing gauge array acts on the matched final pair $y$ by $D_y$, with an isometry accounting for the reversed temporal orientation. Spatial variations enter through the endpoint tangent projections and, on the final pair, a fixed isometry as well. Conditional Gaussian averaging commutes with the gauge action. Thus $q$ is horizontal at the interpolated point even if it was first defined as an average of gradients. The actual normalized wall predictor is bounded by $\|X\|_\infty/b_0$ when $b_0>0$. Its averaged gradient is bounded at fixed regulators by $C[t(1-t)]^{-1/2}$ from the Gaussian kernel. The integrated derivative exists, while the square integrability after averaging over the links follows from the finite integrated prediction energy by Jensen.

After dividing by $\bar v$ the two spatial endpoint gradients have norms at most $|m-d_1|/2$ and $|m+d_1|/2$. The incidence cost is at most two, so the total charge is $|m|^2+|d_1|^2$ with the stated normalization. In contrast each advancing link belongs to precisely one term. Its derivative is represented exactly by $V$ in the chosen frame.

The residual formula follows from
\[
  t(L+\Delta)-\tfrac12(1+u/s)(L+u\Delta)
  =-\frac{1-s}{2s}u L + \frac{s-u^2}{2s}\Delta.
\]
The coefficients have zero mean. On the centered angular functions the form $J$ has multiplier $1-s$ on the odd linear component and one on its orthogonal complement. Consequently Cauchy gives
\[
 |\langle V,h\rangle|^2
 \le J\left(\frac{1-s}{4s}|Lh|^2+
                  \frac{k-s^2}{4s^2}|\Delta h|^2\right).
\]
Here $k\le s$, the two squared norms sum to half the sum of the corresponding squared endpoint norms, and each endpoint derivative has squared operator norm at most 12. This gives the claimed scalar coefficient and also $2\langle V,h\rangle-Q(h)\le J$ even on the nullspace of $Q$. For the physical form one evaluates the latter supremum on the actual raw temporal derivative $\bar v V$, multiplying the residual charge by $\bar v^2$. This is done separately on every bond and component. Any singular matrix penalty is understood as the extended supremum, finite on these particular derivatives by the same inequality.

The chosen positive profile is increasing in $u^2$, hence $s\ge1/3$ by nonnegative covariance with $u^2$ under uniform probability. The coefficient $s/(3(1-s))$ is therefore at least $1/6$. Adding either penalty to the spatial term, the normalized remaining right hand side is $E_\nu |p|^2$, and restoring the scale gives exactly $\bar v\int w^2|q|^2/v$. Jensen against the Gaussian and the unchanged Brownian bridge variance term recover the spatial optimizer in the cited paper. The case $\mu=0$ uses monotonicity directly.

## A sharp test of the angular constant

On one member of the pair take $G=U(1)$ on an even spatial torus and a real unit checkerboard gauge direction $h$. On the other member use zero throughout. For each edge $ab$ write $d=h_a-h_b$, so $\sum d^2=12$. Set all initial links $x=e^{-i\alpha}$ and all matched final links $y=e^{i\alpha}$ for $0<\alpha<\pi/4$. Take the angular test
\[
              p_{ab}(u)=d(1+i u\tan\alpha).
\]
This is a real multiple of the interpolated link, hence horizontal for every vertex direction. It gives
\[
 J=12s(1-s)\tan^2\alpha,\qquad
 \langle V,h\rangle=-6(1-s)\sin\alpha .
\]
The squared pairing divided by $J$ approaches $3(1-s)/s$ as $\alpha\downarrow0$. This verifies sharpness of the angular step with pointwise horizontality. It makes no assertion of saturation at the later tangent projections or realization by a particular Wilson predictor.

If one retains the entire horizontal subspace, a potentially smaller exact matrix charge is available. On that subspace of $L^2(\nu)$ let $A p=(E_\nu p,E_\nu up)$ and $b_h(u)$ be the orthogonal projection of $tD_y h$ onto $\ker(L+u\Delta)^*$. Then $J=\langle p,(I-A^*A)p\rangle$. Since $b_h$ annihilates the nullspace by the proved bound, the exact squared dual norm is
\[
 \|b_h\|^2 + \langle A b_h,(I-AA^*)^+ A b_h\rangle
\]
with the finite-dimensional pseudoinverse. Indeed decompose into the positive singular directions of $A$ and its nullspace. This formula does not need an extra invertibility hypothesis.

Run python3 -IB work/dynamics-resume/temporal_horizontal_check.py, SHA-256 3784f90f10177c138f74e7ba7635b6eb3fb095783fb30c781deec06878f76a0d. The exact rational checks cover 5,760 horizontal values, 576 angular identities and 144 checkerboard sharpness tests. Omitting the odd residual fails in all 576 tested integrals.
