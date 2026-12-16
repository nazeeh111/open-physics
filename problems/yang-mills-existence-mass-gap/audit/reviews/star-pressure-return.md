# Charged graph forms, brackets and the neutral obstruction

Verified Stack+ packet ee2b24506a61dd01ab9da26bb7b8f1e799d2a929e1d2d96475b18e49d264875a at work/channel14/charged-star.md, SHA-256 06416ad307e582fb74f5ec1b357eb1e092c7075fbd8ff8501cebd438d5fd7072. The mixed Fourier identity, uniform star comparison and elliptic-domain steps pass with the conventions below. The stronger conclusion for gauge-invariant excited levels would fail under these graph hypotheses. I give explicit translation-invariant counterexamples in the last section. They use long-range bounded-sum interactions, so they do not settle the nearest-neighbor Wilson model.

## Mixed forms and domains

Complexify all vector spaces of coefficients using the unitary representation, but keep the ambient coordinates real and the scalar gradients real-linear before taking squared component norms. Write $Y_bf(U)=\partial_t f(\exp(te_b)U)|_{t=0}$ on one link. The infinitesimal gauge action at its two distinct ends in this frame has coefficients $e_b$ and $-\operatorname{Ad}(U^{-1})e_b$ when transposed from link to vertex covectors. For a loop they add on the same vertex. The Fourier map with phase $\exp(-i\langle p,u\rangle)$ preserves equivariance since each adjoint action is orthogonal. Plancherel turns multiplication by $u_s-\operatorname{Ad}(U_e)u_t$ into $i$ times the derivatives $B_{eb}$ of the packet, and the $u$ derivatives become multiplication by $ip$. The charge source at unit speed is
\[
             \sum_{v,a}d\rho_v(e_a)\partial_{p_{va}} .
\]
Apply $\partial_{p_{va}}$ to the infinitesimal equivariance identity for $d\rho_v(e_a)f$ and sum. The purely $p$ term vanishes since $\langle[e_a,p_v],e_b\rangle$ is skew in $a,b$ and its derivative in $p_{va}$ is zero. The other terms give $\sum B_{eb}Y_{eb}$. Here $[B_{eb},Y_{eb}]=0$ since $Y_b\operatorname{Ad}(U^{-1})e_b=-\operatorname{Ad}(U^{-1})[e_b,e_b]=0$. The integration-by-parts sign is negative, yielding exactly the cross term of $\tfrac12\sum\|(Y_{eb}-B_{eb})f\|^2$. This is a per-component real scalar form on the mixed space, restricted to the vector equivariant subspace. For invariant scalar functions the cross term vanishes. The opposite sign follows by $p\mapsto-p$, which commutes with gauge transformations. For intermediate velocities use affine interpolation of the forms on the common core before taking closures.

Every $X_{eb}=Y_{eb}-B_{eb}$ is divergence free and complete, with smooth bounded coefficients in the additive directions. Its distributional derivative is closed on its maximal domain. The displayed nonnegative square form on smooth compactly supported mixed functions is therefore closable. The diagonal gauge action, with or without the finite coefficient representation, is isometric on that form. The compact group average projects onto the relevant equivariant subspace and preserves the smooth compact core. Hence averaging approximants yields density there. Fourier images of the original smooth compact core are Schwartz in $p$ with uniform bounds over the compact link variables. They are approximable in the mixed form by gauge-invariant radial $p$ cutoffs. Conversely the inverse transforms of smooth compact mixed tests are Schwartz in $u$. Multiplying them by smooth radial cutoffs in $u$ converges in the ordinary oscillator terms and in the source term for each fixed finite representation since the source grows at most linearly in $u$. These arguments identify the two equivariant closures at the endpoint, without asserting an infinitesimal relative bound for large representations. They also identify the invariant scalar forms obtained by the ordinary Hamiltonian and the mixed squares. The ordinary scalar infimum is attained within invariant functions, for instance by the orbit root-mean-square contraction applied to a core minimizing sequence.

For the latter contraction on the mixed space, if $f$ is smooth of compact support, set $F=(\int |f(g\cdot x)|^2\,dg)^{1/2}$. For the core argument one can use $\sqrt{F^2+\delta^2}-\delta$, still compactly supported after saturation of the original support by the compact gauge group. Cauchy bounds the derivative squared by the corresponding averaged squared derivative. Gauge transformations rotate the horizontal frame at each edge by the adjoint at its source, preserving the summed squared norm. Lower semicontinuity and dominated convergence give $Q_*(F)\le Q_*(f)$. Thus the infimum of $Q_*$ on the full mixed space agrees with its scalar invariant infimum and hence with $E_0$. Removing one vertex can produce isolated remaining vertices. Use the reduced infimum there regardless of whether it is attained. No compact-resolvent statement for that reduced operator is needed.

## Exact brackets, loops and the one-edge kernel

Write $R=\operatorname{Ad}(U^{-1})$, and first give the two endpoint increments distinct coordinates $p_l,p_r$. Let $\partial_l(z)$ denote directional differentiation in $p_l$ along $z$, and similarly at the other end. Then
\[
 X_b=Y_b-\partial_l(e_b)+\partial_r(Re_b),\qquad
 [Y_b,Y_c]=-Y_{[e_b,e_c]},\qquad
 Y_b(Re_c)=-R[e_b,e_c].
\]
The minus sign in the base bracket uses the convention of multiplication on the left of $U$, a right-invariant vector field. For $z=[e_b,e_c]$ this gives
\[
 \begin{aligned}
 [X_b,X_c]+X_z&=-\partial_l(z)-\partial_r(Rz),\\
 [X_d,[X_b,X_c]+X_z]&=\partial_r(R[e_d,z]).
 \end{aligned}
\]
The second residual spans the vertical directions at the right endpoint because the Lie algebra is perfect. Together the two residuals span both endpoints. Identifying endpoints in a loop projects these fields by the sum of the two additive coordinates and still spans the resulting vertical space, even when $I+R$ is singular. Every vertex has an incident edge, and after recovering the vertical fields the original $X_b$ provide all link tangent directions. This proves the bracket condition. The same calculation on the lifted one-edge space precedes any projection, including for a loop of the original graph.

For smoothness of the unweighted one-edge transition density use the sum-of-squares theorem of [Hörmander](https://doi.org/10.1007/BF02392081). The distributional transition law is a solution of the heat equation. In joint positive-time variables one can average the forward and backward equations so that the spatial fields act separately on the two endpoints and both sets satisfy the bracket condition. Symmetry follows from the divergence-free generators and the conservative smooth Brownian flow. There is no explosion since the link is compact and additive stochastic coefficients are bounded. The law is homogeneous under arbitrary $p$ translations and
\[
        (U,p_l,p_r)\longmapsto (U h,p_l,\operatorname{Ad}(h^{-1})p_r).
\]
Consequently its diagonal is constant for every fixed time.

A positivity proof needs no support theorem. For the smooth symmetric kernel $q_t$, every row is a probability density. Its diagonal is strictly positive by the semigroup identity at two half steps. This identity holds pointwise after smoothing. Equivalently obtain the diagonal bound first by integrating on a compact subset of positive row mass, then using continuity. The pointwise semigroup identity can also be justified by local $L^2$ control of rows. Indeed for the homogeneous one-edge law the Cauchy identity for the diagonal follows from convolution of its symmetric probability increments. A local averaging argument for $q_{2a}(x,\cdot)$ near $x$ and Fatou bounds $\int q_a(x,z)^2\,dz\le q_{2a}(x,x)$. The left side is positive because the row is a probability. By transitive isometries the finite $L^2$ row norms are constant and the rows depend continuously on the starting point in $L^2$ by strong continuity of translations. This makes the convolution continuous and promotes its a.e. identity to every pair.

Whenever $q_s(x,y)>0$ the same holds for all $t>s$ by integrating the product $q_{t-s}(x,z)q_s(z,y)$ near $z=x$. Connectedness and positive diagonal for $q_1$ give an integer $n$ with $q_n(x,y)>0$ by following a chain of nearby points along a compact path and integrating over small neighborhoods of them. For $t>2a$,
\[
 q_t(x,y)=\langle q_a(x,\cdot),T_{t-2a}q_a(y,\cdot)\rangle
\]
is real analytic by the selfadjoint spectral theorem. Since $a>0$ is arbitrary, no initial interval of zero values is possible. This proves pointwise positivity at every positive time. Cauchy in the semigroup formula and the constant diagonal give a global upper bound for the density at each such time.

The density with both additive paths confined to a large compact ball is bounded below on any prescribed compact set of terminal increments, uniformly in the initial link. To prove this, split at time one half. The first-half exit event has density bounded by $\sup q_{1/2}$ times its ordinary probability. For an exit on the other half, reverse the path using symmetry of the unweighted kernel. The same estimate applies with exit threshold decreased by the fixed bound on the terminal increments. These probabilities tend uniformly to zero by the homogeneous increment law and continuity of the paths. Subtract their upper estimates from the positive minimum of $q_1$ on the prescribed compact set. This argument requires only the unweighted one-edge heat kernel and avoids regularity assumptions at the boundary of a killed domain.

## Localized comparison

The reduced trial bound can be obtained from positive square roots of densities convolved in the neighboring additive variables. Each $X_e$ commutes with constant translations of these variables. Cauchy in the convolution measure bounds the squared horizontal derivative by the average of the original squared derivative. The extra potential per neighbor is its fixed Gaussian second moment. Differentiating the kernel gives the Fisher bound on ordinary missing additive derivatives, independently of the exterior. A fixed independent Gaussian at $v$ and Haar-constant dependence on new links give an $O(1)$ cost per added edge. With at most $D$ incident edges and bounded total touching interactions this proves $E_0-E_{\rm red}\le C$. The converse form inequality follows by dropping nonnegative terms. This controls the square of the additive coordinate at each vertex on unit vectors with bounded ground excess.

For the star path argument, condition on the unweighted Brownian drivers of the incident edges. The joint one-edge dynamics can be written using a link flow $U(t)=Z(t)U(0)$, and the additive contribution at the second endpoint is a fixed rotated copy of the increment with initial link identity. Thus the unweighted sup-tail cost is uniform and conditioning on these drivers does not bias the other edge drivers. Dropping all nonnegative touching interactions and the $p_v$ potential leaves a time-dependent translation of the remaining quadratic $p$ terms at the neighbors. At each time the exterior generator is a unitary translate of the reduced one, with the same norm bound on its heat propagator. Piecewise constant approximation in time gives the bound by multiplying the short-time norms, and continuous translations converge in the Feynman–Kac integral by bounded convergence on compactly supported test functions. The final shift of the neighboring additive variables is an isometry for each choice of initial star variables. The map on initial star variables itself preserves the product of Haar and Lebesgue measures by triangular translation of $p_v$ and multiplication of the initial links by the given stochastic increments. These facts justify Cauchy in those initial variables and remove any volume factor in the exceptional increment estimate.

For kernel domination one may disintegrate over the paths of the other edges and use **both** independent endpoint increments on every star edge, even for loops. At a good source path these endpoints range in a fixed compact region. The terminal local gauge multiplies the corresponding link endpoints and rotates all additive contributions at $v$. Transfer the discrepancy $\operatorname{Ad}(g)p_v(0)-p_v(0)$ to any one of those contributions. This preserves the product Haar and Lebesgue measures and keeps the endpoints in an enlarged compact set. Exterior paths contributing to the good event already have bounded time-integrated squared coordinates at all neighbors after subtracting the star increments. Confined replacement paths still give a bounded integrated neighboring potential and bounded $p_v$ potential; all other unchanged weights cancel. The uniform restricted-density lower bound and ordinary-density upper bound prove $T\ge c_R T_g A_v$ as a kernel inequality. For a component killed by $A_v$, apply positivity to the difference kernel and use $A_v|f|\ge0$ only inside its integral. More explicitly, $(T-c_RT_gA_v)f=Tf$ and the bound needed is
\[
 \langle f,Tf\rangle
 \le \langle |f|,T|f|\rangle-
             c_R\langle |f|,T_g A_v |f|\rangle.
\]
This last term need not equal $\langle |f|,T_g|f|\rangle$ for an arbitrary gauge-dependent scalar component. **Use the full equivariant vector norm, or a full irreducible multiplet.** For an irreducible gauge representation with a nontrivial factor at $v$, $A_vf=0$ as a vector and $|f|$ is invariant pointwise by unitarity. Then $A_v|f|=|f|$, the scalar modulus estimate applies componentwise by single Cauchy on vectors, and the desired subtraction is exactly the good scalar term. If starting with a scalar isotype, assemble the orbit into an $L^2(K_v)$-valued multiplet by averaging the squared norms, preserving energy and norm. The scalar-component statement in the preliminary packet needs this repair.

## Why a neutral conclusion needs additional hypotheses

There is an explicit obstruction for the stated uniform $D,D'$ assumptions. Use $G=\mathrm{SU}(2)$, a periodic grid with $N$ sites, one loop at each site and ordinary nearest-neighbor edges so the graph is connected. Let $\phi_x$ be the normalized real trace of the loop at $x$. For any nonzero admissible momentum $k$ set
\[
 M=N^{-1}\sum_x e^{ik\cdot x}\phi_x,\qquad
 V=\frac JN\sum_{x<y}(1-\cos(k\cdot(x-y))\phi_x\phi_y).
\]
This smooth translation-invariant potential is a sum of nonnegative gauge-invariant terms with total norm at most $2J$ touching any one vertex. It is long range. Exactly
\[
       V=\tfrac{JN}{2}(1-|M|^2)-\tfrac J2+
                                   \tfrac J{2N}\sum_x\phi_x^2.
\]
Take a product trial function with loop variables supported in smooth conjugation-invariant neighborhoods of signs $\operatorname{sgn}\cos(k\cdot x)$, close enough to the central elements that $\Re M\ge 2/5$ on its support. This is possible because $N^{-1}\sum|\cos(k\cdot x)|\ge N^{-1}\sum\cos^2(k\cdot x)\ge1/2$. Choose each $u_x$ an independent fixed radial Gaussian and the neighboring links Haar-constant. Its non-$V$ energy is bounded by $CN$ with $C$ independent of $N,k,J$. For sufficiently large fixed $J$ we therefore have $E_0\le JN(1-c)/2$ for an absolute $c>0$. By the lower bound on $V$ and nonnegativity of the other terms, a ground state $\psi_0$ has $\mathbb E_{\psi_0^2}|M|^2\ge c-1/N$. The ordinary scalar ground can be chosen positive, gauge-invariant and translation-invariant. At this finite graph one can use the ellipticity of the original Hamiltonian with the compactness of its invariant mixed form, or direct compactness by oscillator confinement in $u$.

The test $M\psi_0$ is gauge-neutral, orthogonal to the ground and in the chosen nonzero momentum up to sign. Its norm stays bounded below. The ground-state identity gives
\[
 \langle M\psi_0,(H_0-E_0)M\psi_0\rangle
       =\tfrac12\int |\nabla M|^2\psi_0^2\le C/N .
\]
This works in every momentum and hence excludes a neutral estimate independent of system size based on just the charged argument and those interaction bounds. At $k=\pi$ on an even cycle one obtains exponential suppression as well. Here $M$ is real. Choose $a>0$ with $a^2<c/2$. On $|M|\le a$, $V-E_0\ge c' N$ for large $N$. With $g=\exp(\epsilon N(a-|M|)_+)$ one has $|dg|^2\le C\epsilon^2 N g^2$ there. The ground identity and the lower bound $V-E_0\ge-CN$ on the complement, where $g=1$, give $\int_{|M|\le a}g^2\psi_0^2\le C'$ for small fixed $\epsilon$. Thus the central region $|M|\le a/2$ has exponentially small mass. An odd bounded smooth sign cutoff transitioning only inside this region, multiplied by $\psi_0$, is an admissible momentum-$\pi$ vector of order-one norm and exponentially small excess energy. This counterexample is a test of the proposed general implications only.

Run python3 -IB work/infrared-resume/star_pressure_check.py at SHA-256 c057c862135229e0175cf27b26abae514c947ed9513a41d2dfef23d5f63bb394. It verifies the free-endpoint and loop ranks for 24 exact signed rotation matrices. Omitting the extra bracket loses the loop rank in nine cases. Another 13,284 exact order-parameter identities verify the potential normalization.
