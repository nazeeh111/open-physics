# Contraction from an individual paired bond

I verified Stack+ packet 6c6b53c10d662cf160557a3ddfc6e85518918b5859b97a552ab7c56acac177cc in work/infrared-resume against single-bond.md SHA-256 aa7917aee61881407a91dbff60bcaf3c50672fe19b8bfdf8fc18322efb73906b. The contraction, physical normalization and inverse multiplier pass with the stated invariant band and paired marginal.

## Separation and regularity

At fixed advancing array $g$, transport $Y$ into the start frames, writing $y=g\cdot Y$. Then $b(Y)=b(y)$, the target is $\psi(y)$ by gauge invariance, spatial gradients transform isometrically, and the transformed Haar factor is unchanged. The joint density of $x,y,Z_t$ is proportional to $a(x)h_t(Z_t-x)b(y)h_{1-t}(Z_t-y)$ with Euclidean Gaussians of covariance $t I/\beta$ and $(1-t) I/\beta$. The time gauges are independent in these coordinates. Conditional on $Z_t$ the two ends are independent. This proves both scalar product identities, since
\[
 \langle f_t(Z_t),\phi(X)\rangle_{L^2}
       =\langle \psi(Y),\phi(X)\rangle_{L^2}=r .
\]
All factors use the same actual bond law. No invariant functions of the pair have been assumed to factor between its components.

The predictor is the quotient of the later convolution with the insertion by the positive later convolution. It is bounded by $\|\psi\|_\infty$ and gauge invariant, and remains in the band. The derivative argument with the two heat equations gives $z'(t)=\beta^{-1}\E|\nabla f_t|^2$ in the open interval. The quotient has the late limit $\psi(y)$ by uniform continuity and Gaussian concentration at the group points, and the early limit $P\psi(X)$ by continuity of the later convolution. Bounded convergence and positivity of the derivative give absolute continuity up to both ends. For $r>0$, the weight $1/(r+z(t))$ is continuous and bounded. Before integration, the derivative of the conditional convolution of $f_t$ is bounded by $C[t(1-t)]^{-1/2}$ from differentiation of its Euclidean Gaussian, with all constants finite at these fixed parameters. This suffices for the continuously differentiable raw test with the required covariance. The Jensen step in the angular comparison uses the averaged energy from the derivative formula. Smooth functions remain dense in the invariant band by ordinary smoothing, followed by the compact gauge projection and finite momentum projection.

## Normalization

The spatial coefficient two is exactly the sum of the two costs from the parallelogram identity at the endpoints. There is a single temporal derivative per component and bond in the advancing frame. At $s=1/3,k=1/5$, the angular coefficients are $1/2,1/5$. In particular $Q$ dominates one tenth the sum of the squared endpoint actions, which controls the temporal functional via gauge invariance. The temporal supremum is finite including singular $Q$. Pairing the raw averaged test against $\phi(X)+\psi(Y)$ gives one. Its squared norm is at least $1/[2(1+r)]$ because the latter sum has squared norm $2+2r$. The inverse cost is
\[
 \int_0^1\frac{z'(t)}{(r+z(t))^2}\,dt
 =\frac1{r+r^2}-\frac1{r+1}=\frac{1-r}{r(1+r)}.
\]
Consequently $\kappa\le2\beta(1-r)/r$ as claimed. The case of zero output needs no division.

The scalar Gaussian model realizes every step of this proof. Define $A_t=r+(1-r)t$ and $C_t=1-(1-r)t$. With $\beta=r/(1-r^2)$ one gets $\Var Z_t=A_t C_t/r$, $f_t=rZ_t/C_t$ and $z=r A_t/C_t$. Hence $f_t/(r+z)=Z_t/(1+r)$ and the projected test is $(X+Y)/[2(1+r)]$. Its energy and variance are $1/(1+r)^2$ and $1/[2(1+r)]$. The pointwise physical threshold $\kappa_j\ge2\beta(\exp(\eps E_*)-1)$ gives summed log rate at least $K\eps E_*=nd E_*$ on the calibrated path. The cutoff extraction at fixed $P,n$ must precede the volume extraction and then the long distance limit. This is a condition on the original unweighted paired law and the specified construction hypotheses remain necessary.

## Dual calculation

Let $C g=(a,b)$ be the two conditional expectations and $B$ the displayed block matrix with off-diagonal $P,P^*$. Then $CC^*=I+B$ and $C^*C=\Pi_X+\Pi_Y$. The norm of $P$ on the band is strictly less than one at fixed regulators by continuity and positivity of the joint density, which dominates a positive multiple of its two marginals in product. Therefore
\[
 (I-C^*C/2)^{-1}=I+C^*(I-B)^{-1}C
\]
by multiplication. Schur elimination gives exactly the two extra costs in the plan. The slack in the message bound is
\[
  \|(I-PP^*)^{1/2}m-(I-PP^*)^{-1/2}(a+Pb)\|^2 .
\]
Conditional separation in the actual folded path gives the message recursion, hence the telescoping. The alternating comparison law is obtained using the two conditional distributions alternately, with each bond sampled in its correct argument order including the edge variable. At lag one the parity-averaged covariance is $(\|a\|^2+\|b\|^2)/2$. At each additional lag propagation inserts the off-diagonal matrix $B$. Summability follows from the strict norm bound. The sharpness statement for this auxiliary path has no reverse implication for a given nonstationary Wilson path.

Run python3 -IB work/dynamics-resume/bond_contraction_check.py, SHA-256 6f348ab620f1adb356c238a916cf7048ea814d1fac6b64a169f51bb936dc4559. Exact rational calculations test 798 scalar Gaussian interpolations, 24 separate unequal-marginal inversions with an extra edge variable and 120 message inequalities, 96 strict. The shortcut omitting the inverse fails on all 24 marginals.

## Gaussian rotation gain

I also verified Stack+ packet 5e6f57ad48b24b5a96beac443029bdc1ce6bd8baba5f94190e032b4589793bd0 in work/infrared-resume against bond-gain.md SHA-256 af6bab130bc3af10cac2d67d45617450f5a351c41d1cb6d19162b2c8f30d85b2. The gain $1+2c_\rho\sigma^2/7$ passes for the stated nontrivial connected group and faithful representation.

The derivative of the Gaussian law as the center moves is the centered score in the display, with positive sign and denominator $\sigma$. Under an endpoint gauge rotation, the invariance of the function and orthogonality of the ambient action imply equivariance of its gradient. Thus this derivative gives $h_aM-Mh_b$ exactly. The Euclidean Gaussian is standard in the real inner product used for the matrix gradient throughout. A vertex direction supported at those two ends has five other incident edges at each end, with squared cost at most that of the corresponding vertex, and one shared edge of cost at most twice the sum. This yields the operator bound $\|D_z\|^2\le7$ on that subspace. The bound uses the absence of parallel nearest-neighbor edges, as ensured by the stated spatial periods. For an output unit vector $e$ the functional of the endpoint directions has squared norm at most $7\sigma^{-2}\operatorname{Var}(\langle e,U\rangle)$. Summing over the real orthonormal output basis gives the Hilbert--Schmidt bound without a factor for the Lie algebra dimension.

The left multiplication and right multiplication contributions to the squared Hilbert--Schmidt norm are evaluated on separate endpoint directions and add. For the normalized real trace metric they are the two quadratic forms of the representation Casimir on the rows and columns of $M$. Its nullspace is exactly the group-fixed subspace by connectedness and the identity $\sum_i|e_i v|^2=\langle v,-\sum_i e_i^2 v\rangle$. At a unitary representation matrix the invariant block is the identity and the two off-diagonal blocks involving it vanish. These blocks are constant under the group measure, and their Gaussian factors cancel identically from the ratio defining $f_t$. This proves the needed support of the gradient without an irreducibility hypothesis.

With $\alpha(t)^2=1+2c_\rho t(1-t)/(7\beta)$, the strict conditional gain exactly pays the square of $\alpha$ inside the integrated derivative estimate. The pairing gains $\int\alpha=A_\beta$ instead. The result is $\|P\|\le[1+A_\beta^2\kappa/(2\beta)]^{-1}$. For comparison, $A_\beta^2=1+c_\rho/(21\beta)+O(\beta^{-2})$ at large $\beta$, so strictness at a fixed regulator by itself supplies no fixed margin above the physical light cone.
