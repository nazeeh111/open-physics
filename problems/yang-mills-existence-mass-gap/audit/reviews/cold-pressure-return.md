# The cold Wilson bridge, pinned gauge volume and covariance determinants

I verified Stack+ root packet 7d2ab137309590544ccc8ab31a614e38faa3f75414bd5ea123afb0cff1724623, work/channel14/cold-bridge.md SHA-256 b4c2018223f762920dec757ac32c872a82b783838a4743c8e805ad194dca880e. Sections 1–3 pass with the final pin spacing $\ell=\lceil\beta^{3/16}\rceil$. This spacing should replace the preliminary choice everywhere for uniformity as $\beta\to\infty$ at fixed $R$. I checked the actual projected kernel normalization, including the two fixed spatial endpoints.

## Pinned Jacobian

Work with the open group coordinates $\exp X_e B_e$ on the integrated links and zero perturbations on the fixed links. The pinned gauge group has one copy of $G$ at every internal unpinned site and identity at all pins and both temporal ends. Every such gauge preserves both product Haar on the integrated links and the weight of the unnormalized bridge, since no fixed endpoint array changes. There are $V-N=N(n-1)$ internal vertices. The compact number $R$ is at most $C\beta^{1/8}$, so the full short circle fits each box of diameter $C\ell$. The three long directions, including internal time, admit partitions with all segment lengths between $\ell$ and $2\ell$. The pin count is $p\le C V/(R\ell^3)$.

For a field vanishing at its pins, transport along a path within that box to the chosen pin. Summing squares over the box and using Cauchy yields $\|\theta\|_2^2\le C R\ell^4\|d\theta\|_2^2$. This uses only the isometric nature of the transports and the number of sites in the box. In particular $L=d^*d$ on the unpinned sites is positive definite and $\|L^{-1/2}\|\le C R^{1/2}\ell^2$. With $\eta=C_0\beta^{-1/2}\sqrt{\log\beta}$ the perturbation parameter is bounded by $C\beta^{-1/16}\sqrt{\log\beta}$ at the stated powers. This tends to zero with $C_0$ fixed before choosing the lower threshold for $\beta$.

Use at every group factor the tangent frame of multiplication on the left, so a variation at the current representative has logarithm
\[
 \log\big(\exp(t\theta_v)\exp(X_e)\exp(-t\operatorname{Ad}(B_e)\theta_w)\big).
\]
Its derivative at zero is $d\theta$ plus a local matrix linear in $X_e$ and a remainder of operator norm $C|X_e|^2$ per block. Bounded incidence, including both ends of a loop, gives $\|E\|\le C\eta$. For $P=L^{-1/2} d^*E L^{-1/2}$ the leading left factor has norm one. Thus $\|P\|\le1/2$ eventually and $\|P\|_{\rm HS}^2\le C\eta^2\operatorname{Tr}L^{-1}$. The determinant is positive by continuity even though $P$ need not be self-adjoint. The absolute error of $\log\det(I+P)$ from $\operatorname{Tr}P$ is at most $C\|P\|_{\rm HS}^2$ by the series. The trace of the linear part is odd in $X$. The quadratic remainder has trace bounded by $C\eta^2\sqrt{b k\,\operatorname{Tr}L^{-1}}$ by Hilbert–Schmidt Cauchy. The inverse trace estimate below therefore gives the proposed expected log Jacobian under every sign-symmetric law on the truncated support.

For injectivity, if two small representatives are related by $g$ then
$|g_v-B_e g_w B_e^{-1}|\le C\eta$. Summing on each pinned path gives $|g_v-I|\le C\ell\eta$, justifying a common small-chart logarithm $\theta_v$. The equivariant Lipschitz logarithm gives $|\theta_v-\operatorname{Ad}(B_e)\theta_w|\le C\eta$. Along the intermediate gauge $\exp(t\theta)$ the two endpoint exponentials differ in the transported frame by at most $C\eta$ by the Lipschitz exponential. Consequently the intermediate link logarithms are at most $C\eta$, with a fixed larger constant allowed in the derivative estimate. The pairing of the integrated derivative against $d\theta$ is at least
\[
       \|d\theta\|_2^2-C\eta\|\theta\|_2\|d\theta\|_2
                                         \ge\tfrac12\|d\theta\|_2^2.
\]
Equal pinned divergences imply $d\theta=0$, hence $g=I$. This includes two arbitrary gauges on an orbit by taking their relative gauge. The argument also excludes residual stabilizers. Connectedness of the small-coordinate part of that orbit is unnecessary.

The change of variables from admissible gauges to pinned divergence is locally smooth with nonzero Jacobian and globally injective on the open admissible set. Left tangent volume is $c_H^k$ times ordinary Lebesgue at each point. The Gaussian-weighted insertion normalized by $c_H^{-k}(\beta/(2\pi))^{bk/2}$ thus averages to at most one. Integrating by invariance gives a lower bound even on orbits that have no representative in the small chart. Enlarging the divergence norm by the omitted pin terms decreases the integrand and is legitimate after this insertion.

## Dirichlet counting and winding

The integrated link count is $3N(n-1)+Nn=4V-3N$. The operator normalization contributes $3V$ factors $z_\beta^{-1}$ and the insertion has $k=V-N-p$ group factors. In the final Gaussian integral the count for the constant $c_H(2\pi/\beta)^{b/2}$ is therefore $4V-3N-3V-k=p-2N$. The error for both $p\log\beta$ and $N\log\beta$ is at most $C V/R^4$ since
\[
 \frac{R^4 p\log\beta}{V}\le C R^3\beta^{-9/16}\log\beta,
 \qquad
 \frac{R^4 N\log\beta}{V}\le C R^3\beta^{-1/2}\log\beta .
\]
Both are uniformly bounded for $R\le C\beta^{1/8}$. The one-link normalization expansion costs $O(V/\beta)$ and the chart density lower costs $O(V\eta^2)$.

For $a=n-1,n$ the forward-plus-backward Laplacian on the consecutive time strip has full diagonal degree eight before any self-loop terms are combined. It vanishes on exterior time values. The opposite time links on each fixed spatial column can be trivialized by transport along the column for the quadratic time energy, giving the lower bound $c/n^2$. The upper bound $16$ follows by the two-edge square inequality. The pinned matrix is a principal minor of the $a=n-1$ Laplacian. Its inverse is dominated after embedding by the full inverse by the variational supremum for the quadratic form. Its determinant equals the full determinant divided by the determinant of the Schur complement on the $bp$ deleted coordinates. That complement is positive and bounded above by $16I$, so the loss is at most $bp\log16$ with the indicated sign.

Write $W=I-L_a/16$. In the interior this is the lazy random walk with stop probability $1/2$ and weight $1/16$ for each of the eight signed moves, transported orthogonally. Boundary killing removes the inadmissible moves without changing the other weights. On a short loop there are two terms, and at $R=2$ the two moves to the same vertex retain different parallel transports. The path expansion with separate moves is valid in both cases. For the free lifted walk the return supremum is bounded by $C j^{-2}$ by integration of the nonnegative characteristic function $\frac12+\frac18\sum_i\cos t_i$ to power $j$. To obtain the off-diagonal bound split at $\lfloor j/2\rfloor$. One half must move by at least $|x|/2$; its tail is at most $Ce^{-c|x|^2/j}$ by bounded independent increments and a union over the fixed coordinates. Bound the other half by the return supremum and sum both possibilities. This gives
\[
          p_j(x)\le C j^{-2}e^{-c|x|^2/j},
\]
including $j=1$ by enlarging the constant.

Summing lifts displaced by $(l_1H,l_2H,l_3R,0)$ and discarding the killing gives diagonal bound $Cj^{-2}(1+\sqrt j/H)^2(1+\sqrt j/R)\le C(j^{-2}+j^{-3/2}/R)$ up to $j=n^2$, using $H\gtrsim n$. For $j\ge n^2$ the bound at $n^2$ gains $\exp(-c(j-n^2)/n^2)$ up to a fixed constant by spectral order, since $W$ is positive semidefinite of norm at most $1-c/n^2$. The sum in $j$ is bounded, proving the diagonal inverse bound and $\operatorname{Tr} L^{-1}\le C V$. In the log determinant series the tail from $j\ge R^2$ costs $O(V/R^4)$ by summation after division by $j$. For $j<R^2$ all nonzero lifts together have return weight at most $C j^{-2}e^{-c R^2/j}$, whose sum with $1/j$ is $O(R^{-4})$.

In the remaining words all signed coordinate counts balance on the lift. Sorting the steps by axis, keeping their order within each axis, preserves the list of time levels before and after every time move. Every interchange involving time remains within the admissible time interval. The fixed sorting sequence for a word uses at most $j^2$ interchanges. The square of the holonomy defect is at most $j^2$ times the sum of the corresponding squared plaquette defects. For each interchange the associated face is a fixed translate of the starting site, possibly with orientation reversal, so summing over admitted starts costs at most the total squared background defect. Repetitions among different interchanges have already been charged in the $j^2$ count. The adjoint trace deficit is nonnegative and bounded by a constant times this squared chord. Thus the $j$th unweighted trace discrepancy from these words costs at most $C j^{-2}j^4\sum_p|I-B_p|^2$. Dividing by $j$ and summing below $R^2$ costs $C R^4\sum_p|I-B_p|^2\le C V/\beta$. This proves the two-sided determinant comparison. At $R=1$ this part is empty.

For each scalar spatial eigenvalue $\lambda$, the ordinary time determinant has recursion $D_a=(2+\lambda)D_{a-1}-D_{a-2}$ with $D_0=1$, $D_1=2+\lambda$. Hence $D_a=\sinh((a+1)\omega)/\sinh\omega$ and $D_a(0)=a+1$. The ratio $D_a e^{-a\omega}=\sum_{l=0}^a e^{-2l\omega}$ lies in $[1,a+1]$. This proves the $O(N\log n)$ error uniformly down to zero eigenvalue. Since $n\asymp\sqrt\beta R$ and $R\le C\beta^{1/8}$ this is within $O(V/R^4)$. The use of $n$ in place of $n-1$ costs $O(N)$.

## Gaussian, linearization and Jensen

The independent direction trial has one centered Gaussian for each positive spatial direction with precision $\beta L_{n-1}$, and one for the positive time direction with precision $\beta L_n$. Its normalization uses $b(4V-3N)$ scalar variables. The diagonal inverse bound gives all scalar variances at most $C/\beta$. The event of all group-coordinate balls contains the rectangle of scalar thresholds $\eta/\sqrt b$. Šidák's inequality for the centered Gaussian rectangle gives a lower bound by the product of individual success probabilities, with no assumption of component independence. The lost logarithm is at most $C V\beta^{-10}$ by making $C_0$ large. Restrict to the **actual** product of link balls or use that scalar rectangle throughout. Either version preserves independence between the four direction arrays and symmetry under a sign reversal of each entire direction. Strict versus weak inequalities on the chart boundary have Gaussian measure zero.

For the face expansion, write $F_I(X)=e^X e^{X'}e^{-Y'}e^{-Y}$ with the transported variables of the packet, and
\[
       Z=e^X e^{X'}(B_p-I)e^{-Y'}e^{-Y}.
\]
The true face minus identity is $F_I(X)-I+Z$, with $|Z|=|B_p-I|$ and $|Z-Z(0)|\le C\eta |B_p-I|$. The first-order array $L=X+X'-Y'-Y$ has mean zero. Thus $\mathbb E\langle L,Z\rangle=\mathbb E\langle L,Z-Z(0)\rangle=O(\eta^2|B_p-I|)$. The remaining contribution from pairing $F_I-I-L$ with $Z$ has the same size. In $\mathbb E|F_I-I|^2$ the linear-quadratic cross vanishes by simultaneous sign symmetry and all further terms beyond $\mathbb E|L|^2$ cost $O(\eta^4)$. This proves the asserted bound after applying $2ab\le a^2+b^2$. Repeated occurrences of a link need no independence in this Taylor step.

For a direction $i$ its coefficient in a face with $j$ is the covariant difference of $X_i$ along $j$, with the opposite sign for the other direction. At each interior vertex the divergence contribution in direction $i$ is $X_i(v)-D_i(v-e_i)^*X_i(v-e_i)$. Its squared norm is the corresponding forward difference after an isometry. The cross terms between different directions vanish by the preserved sign symmetries. For a spatial array, temporal faces include the two end differences with zero boundary spatial perturbations. For the time array the interior divergences use exactly the $n-1$ internal consecutive differences on the $n$ time links. The two missing exterior diagonal terms are nonnegative and can be added to match $L_n$. No commutator correction is needed. This calculation is in expectation rather than pointwise.

Let $Z_{\rm tr}$ be the unrestricted Gaussian integral and $\mathbb P_{\rm tr}$ its law. Dividing the actual truncated integrand by the Gaussian exponential gives the prefactor $Z_{\rm tr}\mathbb P_{\rm tr}(\text{chart})$, followed by the expectation under the conditional Gaussian law. In the logarithm Jensen gives the lower bound by the expected log ratio. The Gaussian quadratic contribution cancels or dominates the expected linearized action and full divergence, with favorable sign for the two extra terms. The error $C V\beta\eta^4$ is at most $C V/R^4$ since $\beta\eta^4=C_0^4\beta^{-1}\log^2\beta$ and $R^4\le C\sqrt\beta$. Background and Jacobian losses are within the same scale. The determinant difference is
\[
 \log\det L-\tfrac12(3\log\det L_{n-1}+
              \log\det L_n)\ge -n E_f-C V/R^4
\]
by the preceding estimates; the pin determinant contributes the full positive factor. Dividing by $\|A\|^n$ uses the *upper* pressure bound. At $r=\beta^{-1/4}$ the two errors per site are $\beta^{-1/2}$ and $\beta^{-3/8}/R$, both within $C/R^4$ exactly under $\beta\ge C R^8$. This gives the claimed pointwise projected bridge bound, without a limit exchange or a common gauge on both temporal boundaries.

I ran python3 -IB work/infrared-resume/cold_pressure_check.py at SHA-256 47efca05e57266d8f37fee89eb594b945f4aa015481cc13347a67a4071a50825. It checks 18 noncommuting signed-rotation slab systems with short periods $1,2,3$ and time lengths $2,3,4$, covering 2,106 integrated links and 288 direction sign assignments. Every expected sum agrees with the four Laplacian energies minus the two temporal boundary terms. Using the forward rotation in place of the inverse on incoming divergence terms fails all 18 systems. Another 232 rational Dirichlet determinant checks include the scalar zero frequency.
