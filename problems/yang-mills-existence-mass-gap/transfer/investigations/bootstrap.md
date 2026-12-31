# What finite Wilson moments can certify about the transfer spectrum

**Scope.** This note gives finite-volume bounds for the actual Wilson action, a comparison for periodic raw correlation matrices and a counterexample to inferring the full spectrum from a degree cutoff alone. It does not prove a positive four-dimensional physical mass. The strongest remaining test is (30) in Section 10. It asks whether multiplying a level's rank by one fixed integer costs a positive physical energy on a nonvanishing fraction of the periodic Gibbs distribution.

The key distinction is between degree on a link and the number of links in a test. At fixed coupling, logarithmic degree on each link suffices for a uniform relative bound on the Gram matrix of an entire finite slice. The tests in that statement can span the whole slice. There is no bound here on the number of test coefficients independent of the slice size.

## 1. A relative bound from finite Schwinger–Dyson identities

Let $G$ be a compact connected Lie group with a fixed faithful unitary representation $\rho$ of dimension $b$. This includes the connected compact simple groups with their distinct global forms. All Haar measures have mass one. On a finite lattice write

```math
 u_p=\operatorname{Re}\operatorname{tr}\rho(U_p)/b,\qquad
 S=\sum_{p\in\mathcal P}\beta_p u_p,\qquad
 d\mu=Z^{-1}e^S\,dU,\qquad \beta_p\ge0 .
```

Here $U_p$ is the ordered plaquette holonomy, with inverses for reversed edges. Fixed boundary links may have arbitrary values. Each free link occurs at most once per plaquette, in at most $j$ plaquettes. In three and four dimensions one can take $j=4,6$, respectively, for ordinary nondegenerate boxes or tori. Write $M=|\mathcal P|$. The proof allows other incidence bounds. Fix a bi-invariant metric, let $D_G$ be its diameter and let $c=\sup_{|X|=1}\|d\rho(X)\|_{\rm op}$. The product $cD_G$ is unchanged by rescaling the metric.

Let $\mathcal A_d$ consist of functions polynomial in entries of $\rho(U_e)$ and their conjugates, of degree at most $d$ **separately on each free link**. All identities are in the algebra of functions on the group, so all its polynomial relations hold. A square means $|p|^2$. Write $f\le_{\rm sq}g$ if $g-f$ is a sum of squares with the degree budget below. The derivative $X_e$ differentiates $U_e\mapsto\exp(tX)U_e$ at zero.

For integers $N\ge1,d\ge0$, put $k=2jN+d+1$. A truncated moment functional is a complex-linear map $L:\mathcal A_{2k}\to\mathbb C$, real on real functions, with

```math
 L(1)=1,\quad L(|p|^2)\ge0\quad(p\in\mathcal A_k),\qquad
 L\big(X_e f+(X_e S)f\big)=0\quad(f\in\mathcal A_{2jN+2d}).
 \tag{1}
```

Use every free link and a basis of Lie algebra directions. An actual probability law representing $L$ is unnecessary. The Wilson expectation satisfies (1) by Haar invariance. This is a full link-polynomial hierarchy. A subset of short single-loop equations does not automatically give (1).

**Theorem 1.** Define

```math
 \delta_p=\frac{(2\beta_p)^N}{N!},\qquad
 \tau_p=\Pr\{\operatorname{Poisson}(2\beta_p)>N\},\qquad
 \kappa=4D_Gc\sum_p\beta_p\delta_p,\qquad
 \alpha=2\kappa-2\sum_p\log(1-\tau_p).
```

For every functional satisfying (1) and every $p\in\mathcal A_d$,

```math
 e^{-\alpha}\mu(|p|^2)\ \le L(|p|^2)\ \le e^\alpha\mu(|p|^2).
 \tag{2}
```

This is a simultaneous matrix inequality for any collection of these polynomials. In particular it has no inverse smallest Gram eigenvalue or inverse event probability. If $B=\max_p\beta_p$, a degree $N=O_G(1+B+\log((1+M)/\epsilon))$ suffices for $\alpha\le\epsilon$ when $0<\epsilon<1$. Indeed $N!\ge (N/e)^N$ gives $\delta_p\le2^{-N}$ for $N\ge4eB$. The same choice bounds the Poisson tail by the corresponding geometric series. An additional $O(\log(1+B))$ to absorb the factor $B$ is included in the stated order.

**Proof.** Write $a_N(v)=\sum_{q=0}^N v^q/q!$ and form two polynomial weights

```math
 R_p=a_N\big(\beta_p(1-u_p)\big),\quad
 A_p=a_N\big(\beta_p(1+u_p)\big),\quad
 R=\prod_p R_p,\quad A=\prod_p A_p.
```

The first weight approximately removes the action. The second restores it after Haar averaging. The identity $1\pm u_p=\|I\pm\rho(U_p)\|_{\rm HS}^2/(2b)$ makes both sums positive in the polynomial sense. For a unit vector $X$, $c\pm X_eu_p$ are sums of squares of degree at most one per free link in the square roots. In fact $X_eu_p=\operatorname{Re}\operatorname{tr}(D V)/b$ with $D=\pm d\rho(X)$ and $V$ a cyclic rearrangement of unitary factors. For $c>0$ use

```math
 c\pm X_eu_p
 =\frac{\|cI\pm DV\|_{\rm HS}^2+bc^2-\|D\|_{\rm HS}^2}{2bc}.
```

For $c=0$ this derivative vanishes. With $v=\beta_p(1-u_p)$ one has

```math
 0\le_{\rm sq}v^N/N!\le_{\rm sq}\delta_p R_p .
```

For the upper bound use $(2\beta_p)^N-v^N=(2\beta_p-v)\sum_{i=0}^{N-1}(2\beta_p)^{N-1-i}v^i$ and $R_p-1\ge_{\rm sq}0$. The weighted derivative cancels all but the last term,

```math
 X_eR+(X_e S)R
 =\sum_{p\ni e}\beta_p(X_eu_p)\frac{v_p^N}{N!}\prod_{q\ne p}R_q .
 \tag{3}
```

Consequently either sign of (3) is at most $c\sum_{p\ni e}\beta_p\delta_p\,R$ in the sum-of-squares order. To see the degree budget, multiply the two elementary inequalities by writing
$c\delta_p R_p\pm (X_eu_p)v_p^N/N! =c(\delta_p R_p-v_p^N/N!)+(c\pm X_eu_p)v_p^N/N!$.

Take $f=A|p|^2$ or $A$. Translate every free link independently on the left, writing $f_g(U)=f(gU)$. The derivative of $L(R f_g)$ along a unit speed path of one component of $g$ has modulus at most $c\sum_{p\ni e}\beta_p\delta_p\,L(R f_g)$ by (1) and (3). Conjugating a Lie direction under a left translation preserves its norm. All square roots used here have per-link degree at most $jN+jN+d+1$. The polynomial inside the derivative identity has per-link degree at most $2jN+2d$. Integration along the paths, including when the starting value is zero, and averaging over $g$ give

```math
 e^{-\kappa}L(R)\!\int f\,dU\ \le L(R f)\le
 e^{\kappa}L(R)\!\int f\,dU .
 \tag{4}
```

There are at most four differentiated links per plaquette. Importantly, this estimate integrates a relative derivative. An absolute bound followed by division by the partition function could lose a factor exponential in the volume.

For each plaquette, binomial expansion on total degree gives

```math
 a_N(2\beta_p)\ \le_{\rm sq}\ R_pA_p\ \le_{\rm sq}\ a_{2N}(2\beta_p).
 \tag{5}
```

All powers through total degree $N$ occur, and the terms missing through $2N$ are sums of squares. Products preserve both bounds within per-link square-root degree $2jN$. Divide (4) for $f=A|p|^2$ by (4) for $f=A$, and use (5) twice. The relative factor comparing $L(|p|^2)$ to $\int A|p|^2/\int A$ is at most $e^{2\kappa}\prod_p a_{2N}(2\beta_p)/a_N(2\beta_p)$. Every scalar ratio is at most $(1-\tau_p)^{-1}$. Pointwise,

```math
 (1-\tau_p)e^{\beta_p(1+u_p)}
 \le A_p\le e^{\beta_p(1+u_p)}
```

by monotonicity of the Poisson upper tail in its mean. Normalizing contributes at most $\prod_p(1-\tau_p)^{-1}$ more. This proves (2). $\square$

**Partial integration with boundary correlations.** Choose a subset $I$ of free links. Form $R_I,A_I$ from only the plaquettes touching $I$, and let $H_I$ average the links in $I$ with Haar measure. The same proof gives for $f=A_I|p|^2$

```math
 e^{-\kappa_I}L\big(R_I H_I(f)\big)
 \le L(R_I f)\le e^{\kappa_I}L\big(R_I H_I(f)\big)
```

with $\kappa_I=cD_G\sum_{p}|\partial p\cap I|\beta_p\delta_p$. By (5), dividing the lower and upper sides by $\prod_{p\sim I}a_{2N}(2\beta_p)$ and $\prod_{p\sim I}a_N(2\beta_p)$, respectively, bounds $L(|p|^2)$. This keeps the full exterior moment functional $f_{\rm ext}\mapsto L(R_I f_{\rm ext})$. No independent boundary law was substituted. The estimate does not make the resulting exterior correlations small.

### Closed matrix groups with more than one component

Infinitesimal identities alone cannot determine the relative weights of connected components. The direct polynomial comparison below works unchanged on any compact matrix group. A finite moment variant of (2) with the same generality uses the following additional tests instead of (1)'s derivative identities. Use $k=3jN+d+1$, keep normalization and positivity, and for every link $e$, set $R_e=\prod_{p\ni e}R_p$, $s_e=\prod_{p\ni e}(1-\tau_p)$. Require

```math
 s_e\,L(R_e H_e|g|^2)\le L(R_e |g|^2)
 \le s_e^{-1}L(R_e H_e|g|^2)
 \qquad(g\in\mathcal A_{2jN+d}).
 \tag{5a}
```

Here $H_e$ is exact one-link Haar integration. These finite matrix inequalities follow directly from the Wilson density. Condition on all other links. The variable factor $R_e\exp(\sum_{p\ni e}\beta_pu_p)$ lies between $s_e e^{\sum_{p\ni e}\beta_p}$ and $e^{\sum_{p\ni e}\beta_p}$, so both sides before comparison have the same conditional Haar mean up to that factor. No gap is used.

For $f=A|p|^2$ or $A$, apply (5a) to the square roots of $(R/R_e)H_I f$ for previously averaged links $I$ excluding $e$. Haar averages of sums of squares are sums of squares by integrating a finite Gram matrix. The factor $R/R_e$ is the product over plaquettes not incident to $e$, so it commutes with $H_e$. The square-root degrees fit the stated budget. This compares $L(R H_I f)$ to $L(R H_{I\cup\{e\}} f)$ within $s_e^{-1}$. Iterating proves (4) with $\kappa=-\sum_e\log s_e$. Equation (2) now holds with $\alpha=-10\sum_p\log(1-\tau_p)$, using at most four links per plaquette. The same extension applies to all the finite matrix bounds below.

## 2. A two-sided transfer bound from a three-dimensional moment matrix

Use a finite three-dimensional spatial graph from the lattice, with $m$ spatial links, arbitrary finite nonnegative spatial Wilson couplings in the sign convention above, and a common temporal coupling $\beta_t>0$. Let $dX$ be spatial Haar measure, $\mathcal H$ its gauge-invariant $L^2$ subspace, $P$ the independent vertex Haar average and $D$ multiplication by $e^{S_{\rm sp}/2}$. Define $C$ on the full slice by the product of convolutions with $w(g)=\exp(\beta_t\operatorname{Re}\operatorname{tr}\rho(g)/b)$. Put

```math
 K=DPCPD,\qquad
 w_n(g)=e^{-\beta_t}a_n\big(\beta_t(1+\operatorname{Re}\operatorname{tr}\rho(g)/b)\big),\qquad
 K_n=DPC_nPD .
```

Here $C_n$ replaces each convolution by $w_n$. A temporal link integration is exactly the average of one endpoint by vertex gauge transformations. Centrality and independent invariance under simultaneous link endpoint transformations give $PC=CP$, also for $C_n$. Multiplication by $D$ preserves $\mathcal H$. These facts identify the Wilson transfer restricted to physical spatial states, with any common scalar normalization suppressed.

The convolution by $1+\operatorname{Re}\operatorname{tr}\rho/b$ has a positive-definite kernel. Products and nonnegative sums preserve positive definiteness, so $C_n$ and $C-C_n$ are positive semidefinite, the latter by summing all omitted terms in the product series. Both $K,K_n$ are compact self-adjoint positive operators with strictly positive continuous kernels after gauge averaging. Their top eigenvalues on $\mathcal H$ are simple. For example, replacing a sign-changing real eigenfunction by its absolute value strictly increases the top Rayleigh quotient, and a nonnegative top eigenfunction is strictly positive by the kernel formula. The top vector is gauge invariant.

Let $B_n=PC_nP$, a finite-rank positive operator. Its range $V_n$ is contained in $\mathcal H\cap\mathcal A_n$ by the kernel polynomial degree, including after gauge averaging. Equip $V_n$ with the Haar inner product. For **any** three-dimensional $L$ from (1) with $d\ge n$, define a finite operator $J_L$ on this space by

```math
 \langle p,J_L q\rangle=L\big(\overline{B_n^{1/2}p}\ B_n^{1/2}q\big).
```

List eigenvalues in descending order with multiplicity, appending zeros when necessary. Write $q_L=\lambda_1(J_L)/\lambda_0(J_L)$, $q_*=\lambda_1(K)/\lambda_0(K)$, and

```math
 \tau_t=\Pr\{\operatorname{Poisson}(2\beta_t)>n\},\qquad
 \eta=1-(1-\tau_t)^m .
```

**Theorem 2.** With $\alpha$ computed from the **spatial** action in Theorem 1,

```math
 (1-\eta)e^{-2\alpha}q_L\ \le q_*
 \le e^{2\alpha}q_L+\eta .
 \tag{6}
```

**Proof.** Before and after gauge averaging the kernels satisfy $0\le K(X,Y)-K_n(X,Y)\le\eta K(X,Y)$ pointwise. Using absolute values of test functions inside the bilinear form gives $\|K-K_n\|\le\eta\|K\|$. The positive-definite series argument separately gives $K_n\le K$ in operator order. The pointwise inequality alone need not give the latter.

The nonzero eigenvalues of $K_n$ equal those of $B_n^{1/2}D^2B_n^{1/2}$ with multiplicity, by applying the two Gram products to $DB_n^{1/2}$. The second operator on $V_n$ is the spatial partition function times $J_{\mu_{\rm sp}}$. Equation (2) compares $J_L$ to $J_{\mu_{\rm sp}}$ in both directions by a factor $e^\alpha$. Both are strictly positive on $V_n$, since $B_n^{1/2}$ has zero kernel there and the spatial density is strictly positive. The min-max principle compares their eigenvalues without a spectral simplicity assumption on the compressed matrix. Thus $q_n=\lambda_1(K_n)/\lambda_0(K_n)$ lies between $e^{\pm 2\alpha}q_L$. Finally $(1-\eta)\lambda_0(K)\le\lambda_0(K_n)\le\lambda_0(K)$ and
$\lambda_1(K_n)\le\lambda_1(K)\le\lambda_1(K_n)+\eta\lambda_0(K)$.
This proves (6), including a rank-one truncation. $\square$

One may bypass Schwinger–Dyson and use the **direct** spatial probability density proportional to $A$ in Section 1. In that case (6) holds with $\alpha=-\sum_{p\in{\rm sp}}\log(1-\tau_p)$ by the pointwise comparison alone. The direct law need not satisfy (1). This gives an independent check using finite Haar integrals.

**Local variant.** On a single output spatial link at most five factors of $K$ contain that link, including the four spatial half-weights. Replace just those factors by degree $n$ Taylor weights as above and take $\tau$ the worst of the five tails with the respective half or full couplings. The new output has degree at most $5n$ on the link. Pointwise kernel domination gives
$\|(1-P_{e,5n})K\|\le5\tau\|K\|$, where $P_{e,5n}$ is the one-link Haar-polynomial projection. Such projections commute with each other and with the gauge action. For any set $A_0$ of output links,

```math
 \left\|\left(1-\prod_{e\in A_0}P_{e,5n}\right)K\right\|
 \le 5\sqrt{|A_0|}\,\tau\|K\|.
 \tag{7}
```

This follows from the projection union bound in squared norm. It makes no assumption on a state outside $A_0$. The projection uses Haar wave functions. Ground-state-transformed polynomial observables have a different inner product.

## 3. Periodic raw correlations at any circumference

Let $\mu_P$ be the four-dimensional Wilson measure with $\ell\ge3$ time slices and periodic time, $m$ spatial links per slice. Choose $d_0$ for the raw test polynomials. Use a single spatial $L$ from Theorem 1 with $d=2n+d_0$, and the exact product Haar functional $H_t$ on temporal links. Set

```math
 W_n=\prod_{\text{temporal plaquettes }p}w_n(U_p),\qquad
 \widehat\mu_P(f)=
 \frac{(L^{\otimes\ell}\otimes H_t)(W_n f)}
 {(L^{\otimes\ell}\otimes H_t)(W_n)}.
 \tag{8}
```

When $f$ is a product of gauge-invariant slice functions $f_i(X_i)$, (8) is the normalized cyclic trace of the matrices with forms $L(f_i\,\overline{B_n^{1/2}p}\,B_n^{1/2}q)$. This follows by expanding the finite kernel of $B_n$ in a Haar-orthonormal eigenbasis and contracting the coefficients around the cycle. The denominator is $\operatorname{Tr}J_L^\ell$. Formula (8) also treats tests that contain temporal links, where a single slice multiplication formula may fail.

**Theorem 3.** On every square $|p|^2$ of per-link degree $d_0$ in its square root,

```math
 e^{-\gamma}\widehat\mu_P(|p|^2)
 \le \mu_P(|p|^2)\le e^\gamma\widehat\mu_P(|p|^2),\qquad
 \gamma=\ell\big(2\alpha-\log(1-\eta)\big).
 \tag{9}
```

**Proof.** Tensor the moment-matrix inequalities of Theorem 1 over the $\ell$ slices and tensor both sides with temporal Haar moments. The comparison costs $e^{\pm\ell\alpha}$ on all squares, including superpositions that correlate different slices. The weight $W_n$ is a sum of squares. Each spatial link occurs in two temporal plaquettes, so the roots of $W_n|p|^2$ have spatial degree at most $2n+d_0$ per link. Each term therefore admits this tensor comparison. The same applies to the denominator, which is positive by comparison with exact spatial Wilson integration. Normalizing costs $e^{\pm 2\ell\alpha}$. Replacing $W_n$ by the true temporal density then costs at most $(1-\eta)^{-\ell}$ after normalization, using the pointwise lower and upper bounds. $\square$

Here $\widehat\mu_P$ is time-translation invariant and time-reflection symmetric, since it uses identical spatial functionals, Haar temporal links and plaquette weights invariant under reversal. These are algebraic identities before any approximation. One can also average $L$ under spatial gauge transformations, which preserve (1).

Let $\theta$ act by time reflection on the arguments of fields, without complex conjugation, and let $\tau_k$ shift their times by $k$ lattice steps. Take $C_F(k)=\mu_P(\overline{\theta F}\,\tau_kF)$ for $F$ any complex linear combination of the test polynomials. For positive integer lags $s_0,h_0$ and $0<r<1$, put

```math
 \mathcal R(F)=r C_F(s_0)+C_F(s_0+2h_0)-(1+r)C_F(s_0+h_0).
```

Use a hat for the same expression in (8). The following signed error bound is useful when there are large disconnected terms,

```math
 |\mathcal R(F)-\widehat{\mathcal R}(F)|
 \le 2(1+r)(e^\gamma-1)\,
 \widehat\mu_P\left(|F-\widehat\mu_P(F)|^2\right).
 \tag{10}
```

To prove it, (9) compares whole Gram matrices on the test space. The difference of the two sesquilinear forms has modulus at $(X,Y)$ at most
$(e^\gamma-1)\|X\|_{\widehat\mu_P}\|Y\|_{\widehat\mu_P}$, by diagonalizing relative to the hatted form on the quotient by its null space. Set $F'=F-\widehat\mu_P(F)$,

```math
 X=\theta(F'-\tau_{h_0}F'),\qquad Y=\tau_{s_0}(rF'-\tau_{h_0}F').
```

The two cross forms equal $\mathcal R$ and $\widehat{\mathcal R}$, respectively, since $\theta\tau_{h_0}=\tau_{-h_0}\theta$ and translations cancel the constants. Time symmetry bounds the two norms by $2\|F'\|$ and $(1+r)\|F'\|$. This proves (10). The right side vanishes exactly for constants. This is a bound for the original raw combination. It does not require subtracting a measured vacuum term in the definition of $C_F$.

One may apply (2) directly to a four-dimensional periodic $L$ and use (10) with its four-dimensional $\alpha$ in place of $\gamma$, after averaging $L$ over the time symmetries. That proof uses no spectral decomposition.

### Why the periodic check is separate

For an arbitrary positive transfer with eigenvalues $1,1/4,15/64$, let the Hermitian test exchange the two excited vectors and annihilate the vacuum. Write $x=15/16$. The periodic autocorrelation at lag $j$ is a positive constant times $x^j+x^{\ell-j}$. At $\ell=100$, $s_0=h_0=1$ and $r=1/2$, the raw expression is negative, although the vacuum spectral ratio is $1/4$. The downward transition has too little thermal weight to cancel the upward one. This finite example exhibits the distinction between vacuum spectral exclusion and differences of two positive excitation energies. Proving (6) alone gives no sign for all periodic raw forms at finite circumference.

## 4. Units, growing boxes and the estimate left open

For the stationary ground-state transfer at lattice time step $a_t$, a sufficient finite test for a physical target $m_0>0$ is

```math
 e^{2\alpha}q_L+\eta\ \le\ e^{-a_t m_0}.
 \tag{11}
```

One needs errors $o(a_t m_0)$ when trying to retain a fixed fraction of a strict mass margin. At nonzero spatial size this is a genuine interacting finite matrix problem. Theorems 1 and 2 allow $N,n=O_G(1+\max\beta+\log((1+M+m)/\epsilon))$ to drive the errors below $\epsilon$. For the periodic calculation the logarithm also contains $\ell$, and the bound on the variance of the renormalized raw fields must be included in choosing $\epsilon$. These choices depend on the regulator and the test family. They concern polynomial degree, not Hilbert space dimension.

For example, suppose one has a specified order of mesh removal and volume exhaustion, $s_0 a_t\to s>0$, $h_0a_t\to h>0$, no wraparound ambiguity, and convergence of all required raw correlations to a reconstructed physical family. For each fixed finite family choose the truncations so that the right side of (10) tends to zero on each coefficient vector. For polynomial test fields with explicit finite coefficients this can always be arranged at finite regulator by using an upper bound from their absolute coefficient sums and (9). For a nonpolynomial field a separate approximation in the measured norms is required. If, **in addition**, $\liminf \widehat{\mathcal R}(F)\ge0$ holds for all these families with a common $r<1$ for the group, the limiting three-time form is nonnegative. Density in the same vacuum representation would then give the spectral exclusion $(0,-\log r/h)$. Neither (11) along a physical trajectory nor this one-sided periodic estimate has been established here. Periodic phase selection, continuity of the field identification, existence and uniqueness of an appropriate vacuum, nontriviality and the Yang–Mills ultraviolet laws require their own arguments.

The missing control in this route is on the low-degree yet spatially extensive degrees of freedom. Keeping a bounded number of links in the moment witnesses loses the relative comparison proof. The tilts in (4) extend over the region being integrated. Transporting a scalar approximation error through these tilts does not show contraction of the exterior correlations. There is no derivation of (11) by repeatedly applying (7).

## 5. Two finite checks with $SU(2)$

### An interacting four-dimensional cylinder

Take one spatial cube with its twelve edges and six plaquettes, open spatial boundary, infinite time and $\beta_t=\beta_{\rm sp}=1$. Write $u=\operatorname{tr}U/2$. In spin $j/2$, $j=0,1,\ldots$, the kinetic convolution has multiplier $c_j$ with

```math
 \frac{c_j}{c_0}=\frac{I_{j+1}(1)}{I_1(1)}
 \le \frac{1}{2^j(j+1)!}.
```

Indeed the class Haar density is $(2/\pi)\sin^2\theta\,d\theta$, $\chi_j=\sin((j+1)\theta)/\sin\theta$, and the convolution multiplier is $\int \chi_j e^{\cos\theta}/(j+1)$. Orthogonality of cosines or integration by parts gives $2 I_{j+1}(1)$, where $I_k(1)=\sum_{q\ge0}(1/2)^{2q+k}/(q!(q+k)!)$. The bound follows termwise.

Every nonconstant gauge-invariant component in the decomposition by link representations has at least four nontrivial links. A vertex with a single nontrivial incident representation cannot have an invariant tensor, so a nonempty occupied subgraph contains a cycle, and the shortest cube cycle has length four. Hence on the orthogonal complement of the constant in $\mathcal H$, $C\le c_0^{12}/256$. Decompose $K$ into its rank-one constant contribution after sandwiching by $D$ and the remaining positive operator of norm at most $e^6c_0^{12}/256$.

The rank-one term has norm $c_0^{12}\int e^{\sum u_p}dX$. This last integral is at least $7/4$. To see this, multiply each positively oriented $i$-link at $x$ by the center sign $(-1)^{\sum_{j<i}x_j}$. Every plaquette changes sign and Haar measure is unchanged. Average the two exponentials and bound $\cosh v\ge1+v^2/2$. Distinct faces have zero Haar cross expectation because at least one link occurs in only one of them, and each face has second moment $1/4$.

It follows by min-max that

```math
 q_*\le \frac{e^6}{448}<0.901 .
```

This yields the proposed raw inequality in the stationary vacuum on this cylinder for $h=a_t$, any positive integer lattice lag $s/a_t$, and $r=0.901$. The cylinder has finite spatial volume. This bound deteriorates with increasing numbers of plaquettes or increasing coupling.

### A finite matrix with nonconstant spatial weight

Use one open spatial square and $\beta_t=\beta_{\rm sp}=1$ as a small test of the matrix construction. This example is lower dimensional. The invariant functions are class functions of its single holonomy. For $n=N=16$ expand $a_n(1+u)=\sum_j b_j\chi_j$. The common factors $e^{-1}$ cancel. Put $v_j=b_j/(j+1)$. The direct polynomial version of $J$, up to scale, is the rational matrix

```math
 J_{jk}=v_j^2v_k^2\!\!\sum_{\substack{|j-k|\le l\le j+k\\ j+k+l\ {\rm even}}} b_l,\qquad 0\le j,k\le n .
```

The four temporal link convolutions give $v_j^4$. The spatial integral uses the product rule $\chi_j\chi_k=\chi_{|j-k|}+\chi_{|j-k|+2}+\cdots+\chi_{j+k}$. The accompanying [exact arithmetic check](../checks/bootstrap.py) constructs the matrix, encloses its leading eigenvalue ratio and accounts for both omitted tails. It also checks the cube estimate, a periodic failure and a gapless finite-degree example. No floating-point value is used to accept a bound.

Run `python3 -IB checks/bootstrap.py` from the project folder containing this note's parent directory. The checks give

| Quantity | Enclosure or exact value |
|---|---|
| $SU(2)$ one-plaquette mean at $\beta=1$, radial Schwinger–Dyson and independent Bessel series | $[0.240193723870089741,0.240193723870089742]$ |
| Upper bound $e^6/448$ for the open cube | $[0.9005106997,0.9005106998]$ |
| True stationary transfer ratio on the open square | $[0.00294802478,0.00294802502]$ |
| True periodic raw form on the square, test $\chi_1$, $\ell=8,s_0=h_0=1,r=1/2$ | $[0.0012938362,0.0012938506]$ |
| Separate gapless binary example below | $-1/480$ |

For the square the check bounds the leading two eigenvalues of a four-by-four principal block by exact inertia. To bound the effect of the other rows, write $J=VV^*$. The other Gram product $V^*V$ splits into the first four rows' contribution and a positive remainder of norm at most its trace. This trace is precisely the omitted diagonal sum of $J$. The interval is then widened using (6) for the direct spatial law. For the periodic form the code contracts all seventeen characters with integer common factors that cancel, then widens the result by (10). For the one-plaquette law the moments $m_k=\mu(u^k)$ obey $m_{k+2}=m_k+k m_{k-1}-(k+3)m_{k+1}$ by integrating the derivative of $u^k(1-u^2)^{3/2}e^u$ on $[-1,1]$, omitting the $k=0$ derivative term. The inequalities $|m_k|\le1$ through $k=21$ bound $m_1$.

For a small exact illustration of the hidden signal, begin with independent Haar $SU(2)$ class angles at integer times. Use $h(\theta)=\operatorname{sgn}\cos((D_0+3)\theta)$. Its Haar integrals against $\chi_j$ vanish through $j=D_0$ and equal $-2/\pi$ at $j=D_0+1$, by integrating $h(\cos j\theta-\cos((j+2)\theta))/\pi$. Draw $x$ uniformly on $[0,1]$, then a stationary symmetric binary Markov chain $z_t$ with nonconstant eigenvalue $x$. Independently at each time given the chain, tilt the Haar observation by $1+z_t h/2$. The signal $h$ has correlation $1/(4(k+1))$ at positive integers $k$ since $\int_0^1 x^k dx=1/(k+1)$. At $s_0=2,h_0=1,r=1/2$ its raw form is $-1/480$. This smaller check illustrates the principle. The four-dimensional construction below has a different hidden process.

## 6. A massless scalar invisible to an arbitrary finite degree on every link

Here the integration law itself is allowed to change. This identifies what a finite moment test alone cannot exclude. It also explains why imposing the **exact** Wilson transfer outside the moment cutoff in Theorem 2 is essential.

**Theorem 4.** Fix a finite $\beta\ge0$, a degree $D_0\ge0$ and a translation- and hypercubic-invariant, site-reflection-positive infinite-volume Wilson Gibbs measure $\mu$ on $\mathbb Z^4$ for the above nontrivial connected $G$. For example take a subsequential limit of periodic measures. There is a law $\nu$ on the same links with these properties.

1. For **every finite support** and every polynomial $F$ of per-link degree at most $D_0$, $\nu(F)=\mu(F)$. In particular all Wilson Schwinger–Dyson tests for which the final polynomials fit the budget match. This includes arbitrary separations and many-link products, with no bound on total degree apart from the per-link restriction.
2. The new law is gauge invariant, invariant under signed permutations of the axes and translations by $2\mathbb Z^4$, and reflection positive across all coordinate planes with even integer coordinate. These are coarse symmetries. No claim is made of positivity at every fine reflection plane for arbitrary high-degree tests.
3. On the resulting positive transfer with time step four in lattice units, the spectral measure of a bounded local gauge-invariant function has support approaching one from below. An explicit sum of plaquette traces of degree $D_0+1$ also sees this gaplessness.
4. Along isotropic cutoffs $a\downarrow0$, even with $D_0=D_0(a)$ and $\beta=\beta(a)$ arbitrary finite at each cutoff, an explicitly normalized sequence of local binary observables has all joint smeared moments converging to those of a massless free scalar in four dimensions. Mixed moments with the degree-limited observables factor exactly at each cutoff.

The altered link law is not the Wilson Gibbs law. The extra scaling field does not belong to the closure of the designated degree-limited test family by this argument. This is a diagnostic of missing hypotheses concerning dynamics and generation of the physical space, not a counterexample to Yang–Mills mass generation.

### Proof of the local construction

Use centers $c=2n+\mathbf 1$ for $n\in\mathbb Z^4$. Call the eight links incident at each center radial and orient them outwards for the argument. Let $E$ denote all nonradial links. No unit plaquette has two different centers among its vertices. Conditioned on $E$, the radial link collections are independent under $\mu$, with strictly positive conditional densities $\mu_c(\cdot\mid E)$ from their incident plaquettes. Indeed for any finite set of stars the Gibbs conditional given all other links factors this way and no longer depends on other stars. Each density uses only the cube $c+[-1,1]^4$.

Write

```math
 Q_c=\sum_{p\ni c}\operatorname{Re}\operatorname{tr}\rho(U_p^{D_0+1}),
```

where $p\ni c$ means that $c$ is a vertex. For every fixed $E$, $Q_c$ is outside the real radial polynomial space $V$ of per-link degree $D_0$. To check this choose two perpendicular outgoing links in one plaquette, with holonomy $u b_1 v^{-1}$ after a possible reversal. Choose a circle in $G$ whose largest absolute weight in $\rho$ is $w>0$. Set $u=g(t)$, $v=g(-s)b_1$ for this circle $g$. The chosen term has a nonzero Fourier coefficient at $((D_0+1)w,(D_0+1)w)$ in $(t,s)$. Its real part has nonnegative weight multiplicities there. No other term uses both radial links, and $V$ has neither such frequency. This proves the assertion uniformly in the exterior values.

Choose a best approximation $p_c\in V$ to $Q_c$ in $L^1(\mu_c)$, selecting minimum Haar $L^2$ norm among minimizers. Existence follows from finite-dimensional coercivity and the selection is unique by strict convexity of the squared norm. For measurability one may add $k^{-1}\|p\|_{L^2({\rm Haar})}^2$ to the objective and let $k\to\infty$. At each finite $k$ the unique minimizer varies continuously with the exterior by compactness of bounded coefficient sets. The limit is the stated selection by comparison with the minimum-norm minimizer. Invariance of the norms and of $V$ gives gauge and geometric equivariance.

The real analytic residual $Q_c-p_c$ is nonzero as a function on the connected product group. Its zero set has Haar measure zero, hence also $\mu_c$-measure zero. Define

```math
 Y_n=\operatorname{sgn}(Q_c-p_c),\qquad \operatorname{sgn}(0)=1 .
```

The first variation of the $L^1$ objective, justified by bounded convergence in each direction, gives

```math
 Y_n^2=1,\qquad
 \mu_c(Y_n p)=0\ (p\in V),\qquad
 a_c(E)=\mu_c(Y_n Q_c)=\inf_{p\in V}\mu_c(|Q_c-p|)>0 .
 \tag{12}
```

For fixed $\beta,D_0$, $a_c$ has a uniform positive lower bound in $E$. Conditional densities have a common positive lower bound against Haar, and the Haar $L^1$ distance is continuous in the exterior by the distance-to-a-subspace inequality. It is everywhere positive on a compact space. No lower bound independent of the coupling or degree is used for the binary field.

### A reflection-positive law on links

Take an independent real massless Gaussian lattice field $\phi_n$ with covariance

```math
 G(x)=\int_{[-\pi,\pi]^4}
 \frac{e^{ik\cdot x}}{4\sum_i\sin^2(k_i/2)}
 \frac{d^4 k}{(2\pi)^4}.
```

This is finite at zero. It is reflection positive through the coordinate midplanes. In a partial spatial Fourier transform the time covariance at momentum $\mathbf k$ is $e^{-\omega |t|}/(2\sinh\omega)$ with $\cosh\omega=1+2\sum_{i=1}^3\sin^2(k_i/2)$, obtained by solving the second-order difference equation. The single singular momentum is integrable. Reflection across a midplane therefore gives a positive integral of rank-one kernels. The Gaussian assertion follows by expanding in Wick polynomials, where each degree uses a symmetric tensor power of this kernel, then by finite-dimensional Gaussian $L^2$ density.

Keep the original law of $E$, independent of $\phi$. For a constant $0<\epsilon<1$, conditionally sample the radial stars independently using

```math
 (1+\epsilon\sin(\phi_n)Y_n)\,\mu_c(\cdot\mid E).
 \tag{13}
```

These are strictly positive normalized densities by (12). Integrate out $\phi$ to get $\nu$ on links. For any $F$ as in item 1 and any finite set $S_0$ of distinct centers,

```math
 \nu\left(F\prod_{n\in S_0}Y_n\right)
 =\mu(F)\ \mathbb E\!\prod_{n\in S_0}\epsilon\sin(\phi_n).
 \tag{14}
```

To check it, integrate the radial variables in each monomial given $E,\phi$. Terms with one uncancelled $Y_n$ vanish by (12). Inserting $Y_n$ changes the surviving factor from 1 to $\epsilon\sin(\phi_n)$. Powers reduce by $Y_n^2=1$. Thus (14) is stronger than equality of the degree-limited moments.

The coarse symmetries follow from the construction. For a bounded positive-half cylinder test and its reflection through an even plane, only finitely many factors in (13) matter. Include all stars whose radial variables enter the test and their reflected partners. All remaining factors integrate to one. Each selected cube lies entirely on one side including the reflection plane. The finite product is a positive-half multiplier times its reflection. Apply reflection positivity of the product of the Wilson and Gaussian laws to the multiplied test. This proves item 2 without assuming a transfer for the modified law.

### Spectral detection and the continuum scaling

For $n\ne m$ set $b_0=\epsilon e^{-G(0)/2}$. Gaussian integration gives

```math
 \nu(Y_n)=0,\qquad \nu(Y_n Y_m)=b_0^2\sinh G(n-m).
 \tag{15}
```

Also $G(x)=1/(4\pi^2|x|^2)+O(|x|^{-4})$ at infinity. One derivation subtracts a smooth cutoff near zero times $e^{-|k|^2}/|k|^2$ from the multiplier. The remainder on a shell of radius $\rho$ has derivatives of order $j$ bounded by $C_j\rho^{-j}$, by Taylor expansion of the sine denominator. A smooth dyadic partition and integration by parts bound each shell's Fourier integral by $C_J\rho^4(1+\rho|x|)^{-J}$. Sum with $J>4$. Extending the subtracted term to all of $\mathbb R^4$ changes its transform by a rapidly decreasing function. Its transform is $\int_1^\infty(4\pi t)^{-2}e^{-|x|^2/(4t)}dt=(1-e^{-|x|^2/4})/(4\pi^2|x|^2)$.

In the reflection quotient at time zero, shifting by two fine steps defines a self-adjoint contraction $S$. For completeness, symmetry follows from reflection and translation. On cylinder tests $\|S F\|^2\le\|F\|\|S^2 F\|$ and $\|S^jF\|\le\|F\|_{L^2(\nu)}$. Iteration gives $\|SF\|\le\|F\|$, including null vectors. Use the positive contraction $T=S^2$, so its step is four fine spacings. For $F$ the binary observable centered one fine step above the plane, its support is in the closed positive half and

```math
 \langle F,T^k F\rangle=b_0^2\sinh G((2k+1)e_0).
```

The limit is zero, so its spectral measure has no atom at 1. Its decay is a nonzero multiple of $k^{-2}$ to leading order, ruling out any support bound $x\le r<1$. For any fixed integral lags $s_0,h_0$ in this transfer, the raw form fails on a sufficiently late translate of $F$. Indeed, writing $C(j)=\langle F,T^j F\rangle$ and $D(j)=C(j)-C(j+h_0)$, one has $D(j)$ nonnegative decreasing by the spectral theorem. If $D(s_0+2k+h_0)\le rD(s_0+2k)$ for every $k$, then $D(s_0+2(k+ h_0))\le rD(s_0+2k)$. Summing the differences would give exponential decay of $C$, a contradiction.

For $Q_c$ in place of $Y_n$, the result for two distinct centers is the Wilson raw correlation plus
$b_0^2\sinh G(n-m)\,\mathbb E_\mu[a_c(E)a_{c'}(E)]$. The added term decays to zero and is bounded below by a positive multiple of $|n-m|^{-2}$ at fixed cutoff. The Wilson correlation minus its limiting constant is nonnegative for the same reflection and four-step transfer. Thus its potentially nonzero constant cannot hide the spectral accumulation seen by the polynomial $Q_c$ in the modified law.

For the continuum statement let $l=2a$ be the center spacing, $x_n=l(n+\mathbf 1/2)$, and $f\in C_c^\infty(\mathbb R^4)$. In the joint construction (13),

```math
 \frac{l^3}{b_0}\sum_n f(x_n)Y_n
 = l^3\sum_n f(x_n)\phi_n+o_{L^2}(1).
 \tag{16}
```

Indeed $\mathbb E[Y_n\phi_m]=b_0 G(n-m)$. Off the diagonal the residual $Y_n-b_0\phi_n$ has covariance $b_0^2(\sinh G-G)$, absolutely summable since $G^3=O(|x|^{-6})$. Including the finite diagonal, the smeared error variance is $O(l^2)$. The Gaussian right side converges jointly to the field with covariance $1/(4\pi^2|x-y|^2)$ by the asymptotic above and Riemann sums. The near-diagonal contribution within radius $\delta$ is $O(\delta^2+l^2)$ from $G(x)=O((1+|x|)^{-2})$.

All fixed moments converge as well. Conditional on $\phi,E$, the binary variables are independent with means $\epsilon\sin\phi_n$. For coefficients $u_n=l^3 f(x_n)/b_0$ the centered noise has sub-Gaussian exponential moments uniformly by the bounded independent variable inequality, since $\sum |u_n|^2=O(l^2)$. The conditional mean $\sum u_n\epsilon\sin\phi_n$ as a function of standard Gaussian coordinates has squared Lipschitz constant at most $\epsilon^2\sum |u_nu_m G(n-m)|=O(1)$. For a Lipschitz smooth function $g$ of a standard Gaussian $Z$, symmetrize by an independent $Z'$ and integrate the derivative along $Z\sin t+Z'\cos t$, $0\le t\le\pi/2$. Jensen's inequality and independence of the tangent Gaussian give
$\mathbb E e^{s(g-\mathbb E g)}\le e^{\pi^2s^2\operatorname{Lip}(g)^2/8}$.
This proves uniform integrability of every fixed power, also for real linear combinations of the smeared variables. Equation (14) gives the asserted factorization for any mixed product still within the degree budget. $\square$

**What the comparison changes.** It only changes conditional laws beyond the tested degree. Under the original Wilson law (12) makes the binary stars independent given the exterior, with zero conditional means. Under (13) they carry a massless scalar. All the low-degree tests agree even on arbitrarily large supports. This does not undermine (6), which uses the exact Wilson convolution for omitted modes. It does preclude replacing that dynamical input by agreement of the tested moments alone.

**Extension of the counterexample to disconnected groups with nonabelian simple Lie algebra.** To ensure that the residual in (12) is nonzero on *every* connected component, one can use $Q_c=\sum_{p\ni c}(\operatorname{tr}\operatorname{Ad}(U_p))^L$ instead. In this extension the visible polynomial may have degree higher than $D_0+1$, at most $2L$ per link. The adjoint representation is realized by conjugation on the Lie algebra inside the matrix algebra.

Here are the details. The adjoint representation of the identity component on the complexified compact simple Lie algebra is irreducible. Indeed the real representation has no proper invariant subspace by simplicity. A proper complex invariant subspace and its conjugate would have zero intersection and span the whole space by real irreducibility. Acting by $i,-i$ on the two would yield a real complex structure $J$ commuting with all brackets. Then ${\rm ad}_{JX}=J{\rm ad}_X$, and $\operatorname{tr}{\rm ad}_{JX}^2=-\operatorname{tr}{\rm ad}_X^2>0$ for nonzero $X$, impossible since the adjoint operators are skew-adjoint in an invariant metric.

Choose a circle with largest adjoint weight $w_{\rm ad}>0$ and largest absolute $\rho$-weight $w_\rho$. Choose $Lw_{\rm ad}>D_0w_\rho$. In every component of $G$, one can choose $b_2$ with $\operatorname{tr}(P_{w_{\rm ad}}\operatorname{Ad}(b_2))\ne0$, where $P_{w_{\rm ad}}$ is the weight projection. Indeed the complex span of $\operatorname{Ad}(G^\circ)$ is the full matrix algebra by matrix-coefficient orthogonality, and multiplying by an invertible representative preserves that span. In any fixed radial component choose $u_0,v_0$ with $u_0 b_1 v_0^{-1}=b_2$ in the required coset. Now $u=g(t)u_0,\ v=g(-s)v_0$ gives the same mixed-frequency argument by cyclicity of the trace, with frequency $Lw_{\rm ad}$. The residual is nonzero on every radial component. The connected proof of (12) and everything after it therefore applies component by component.

## 7. A countable family aimed at the November construction

This section is an implication from the published **statement** of the November construction, conditional on its hypotheses. It uses the following source files at the common revision `c1bb5a5566b2bad9d593980d470439f815895317` of the [November repository](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills). It is a human derivation, not a new kernel verification of that project.

* [Geometry](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Geometry.lean) defines a closed matrix group with simple Lie algebra. This is why (5a) and the direct comparison cover more than connected groups.
* [Wilson lattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonLattice.lean), [cutoff trajectory](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CutoffTrajectory.lean) and [lattice fields](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean) fix the trace normalization, mesh, logarithmic bare coupling, translations, microscopic adjoints and finite raw labels at each grade.
* [Finite volume](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FiniteVolume.lean) supplies fixed-period convergence of the joint point configurations. [Existence](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean) requires convergence along a chosen refinement to the unselected point functions.
* [Correlation hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean) supplies continuous local insertions, surjectivity of the labels, permutation symmetry, character continuity, the phase average and full support. [Vacuum reconstruction](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/VacuumReconstruction.lean) supplies each phase's ordered tube, joint tempered boundary, tensor tests, time-slice growth and common adjoints. [Wightman data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Wightman.lean) supply the spectral measure, covariance, cyclic domain and uniqueness of the translation-invariant vector.

Fix one hierarchy from a single refinement. Let $\pi$ be its probability measure on characters $\chi$. The phase selected by the construction is included even if it has zero individual probability.

### Point words and their physical Hilbert space

An ordered point word $w$ is a finite list of field labels at real spatial positions and strictly increasing positive Euclidean times. Include the empty word. Its reflection $w^*$ reverses the list, negates the times and takes the physical adjoints. Let $S_\chi$ be the phase point functions. Then there are vectors $v_\chi(w)$ in the phase's Wightman space satisfying

```math
 S_\chi(w^*,\tau_t w')=
 \langle v_\chi(w),e^{-tH_\chi}v_\chi(w')\rangle,\qquad t\ge0 ,
 \tag{17}
```

where $H_\chi$ is the generator with real temporal translations $e^{itH_\chi}$. These vectors span a dense subspace. This assertion concerns words separated in Euclidean time. It does not require a sharp-point field acting on the Minkowski vacuum.

Here is a derivation. Fix the phase. On finite sums of products of Schwartz tests in the $l$ variables, send a tensor to the ordered product of its $l$ smeared fields applied to the vacuum. The squared norm is the joint $2l$-point boundary evaluated on the reversed conjugate tensor with adjoint labels, times the original tensor, by the adjoint and boundary axioms. Continuity of that joint boundary and tensor-product density extend the map to a Hilbert-valued tempered distribution $\Psi$ in all $l$ variables. For instance tensor-product density follows from the rapidly decreasing Hermite coefficients of Schwartz functions. This argument also gives the mixed Gram identity for two different lists.

Use Fourier waves $e^{i\sum p_i\cdot x_i}$, with the time sign fixed by the translation representation. The Fourier support of $\Psi$ obeys

```math
 P_i=\sum_{j=i}^l p_j\ \in\ \overline V_+ \quad (1\le i\le l).
```

Indeed, translating the suffix starting at $i$ by $y$, pairing with a polynomial-domain vector and moving the prefix to the left by the adjoint law gives a matrix coefficient of the translation representation on the suffix vector. Its frequency in $y$ is $P_i$ and lies in the forward cone. Testing in $y$ with Fourier support away from the cone, then using tensor-product density and density of the polynomial domain, gives the support statement. The vacuum expectation also has $P_1=0$ by simultaneous translation invariance.

At imaginary time heights $0<u_1<\cdots<u_l$, put $u_0=0$. The damping exponent $\sum u_j p_j^0=\sum (u_i-u_{i-1})P_i^0$ bounds a positive multiple of the full momentum norm on this support. Consequently the Fourier–Laplace transform of $\Psi$ is a genuine Hilbert vector at these heights and any real positions. One can multiply the damped wave by a smooth cutoff equal to one near the support and contained, outside a ball, in a slightly larger cone with the same strict damping. This makes a Schwartz test, locally uniformly for the complex times and all their derivatives. Its value is independent of the cutoff. The scalar vacuum transform uses only strict ordering since $P_1=0$.

The scalar transform equals the supplied tube. To see uniqueness, fix ordered heights $u$, transform the real variables in a tube slice of heights $r u$, and write the transform as $W_r$. The slice growth and local Cauchy estimates justify differentiation against Schwartz tests for $r>0$. The Cauchy–Riemann equations give $\partial_r W_r=-(\sum u_j p_j^0)W_r$. Against compactly supported smooth momentum tests, $e^{r\sum u_jp_j^0}W_r$ is therefore constant. Taking $r\downarrow0$ identifies this constant with the prescribed distributional boundary. The varying compact test is legitimate by equicontinuity of a convergent family of tempered distributions. This determines each slice as a distribution and then pointwise by continuity.

The mixed Gram identity continues to strictly positive heights on the two words by applying the tensor product of the two damped Fourier tests. Complex conjugation and reversal give negative ordered heights on the first word. Both cutoffs equal one near the joint Fourier support, where the damping factors multiply to the scalar one. This proves (17) at $t=0$. For a common real time translation of the second word the vector transforms by $e^{itH_\chi}$. The translated vector and its unitary orbit extend holomorphically into the upper half-plane with the same continuous real boundary, the latter by nonnegative energy. Scalar Schwarz reflection of their difference proves equality at imaginary shifts. This gives (17). The empty word gives the vacuum.

If a vector is orthogonal to all such point words, the corresponding scalar transforms vanish on every open set of strictly ordered positive imaginary times at fixed real spatial positions. Holomorphic uniqueness, successively in the time coordinates, gives vanishing on the connected positive ordered tube. Taking the boundary yields orthogonality to every polynomial-domain vector. This last boundary passage also follows directly by multiplying the Fourier test by the damping factor, which tends to one on the cone when paired with Schwartz functions. Cyclicity gives density. By continuity of the vectors, rational coordinates suffice. By the finite raw width at each grade, the linear quotient onto the physical fields and coverage of all labels, one can restrict labels to the images of raw coordinate basis tokens. Multilinearity gives the same dense **span**. None of these choices requires a common countable orthonormal basis of the different phase spaces.

### From scalar words to a gap, including phases of zero probability

Enumerate these countably many words $w_j,\ j\ge1$. For fixed physical $s,h>0$, define

```math
 D_{\chi,j}(k)=S_\chi(w_j^*,\tau_{s+kh}w_j)
                -S_\chi(w_j^*,\tau_{s+(k+1)h}w_j),\quad
 D_j(k)=\int D_{\chi,j}(k)\,d\pi(\chi).
```

By (17) each sequence is a moment sequence on $[0,1]$, since an energy $E$ contributes $x^k$ with $x=e^{-hE}$ and positive weight $e^{-sE}(1-x)$ times the spectral measure. The zero eigenspace drops out. W0 and the forward cone identify that eigenspace with the vacuum line. At fixed $j,k$, $D_{\chi,j}(k)$ is continuous in $\chi$.

It suffices to test the proposed raw sign for the **individual** words and their translates by $kh/2$ at the three prescribed lags, in the unselected limit. This gives $D_j(k+1)\le rD_j(k)$ by translation invariance. If this scalar inequality fails for some $\chi,j,k$, continuity gives an open set with $D_{\chi,j}(k)\ge c_0>0$ and $D_{\chi,j}(k+1)\ge(r+\zeta)D_{\chi,j}(k)$ for some $\zeta>0$. Indeed a positive moment with zero predecessor is impossible. Cauchy–Schwarz gives log-convexity $D(k+1)^2\le D(k)D(k+2)$ and hence the lower bound $c_0(r+\zeta)^q$ at $k+q$ on this same set. Integration contradicts the upper bound $r^{k+q}D_j(0)$ because the open set has positive probability. Thus every phase obeys all the ratio bounds. Any positive measure on $x>r$ in these weighted moments would contradict their geometric upper bound. The corresponding spectral projection therefore annihilates every $v_\chi(w_j)$, hence vanishes by density. This proves the full three-time matrix inequality in each phase, **conditional** on the specified scalar signs in the unselected limit.

There is also a single sequence computing the exact lower edge over all phases. Let $m_*=\inf_\chi\inf(\operatorname{spec}(H_\chi)\cap(0,\infty))$, using $+\infty$ for the empty infimum, and form

```math
 A_n=\sum_{j=1}^{n}2^{-j}\frac{D_j(n)}{1+D_j(0)}.
 \qquad
 \lim_{n\to\infty} A_n^{1/n}=e^{-hm_*}.
 \tag{18}
```

All quantities use a fixed choice of units for the measured fields. The denominator may equivalently use a fixed positive reference with the same units as $D_j$ in place of 1. The upper bound follows termwise from the spectral support. For $0<r<e^{-hm_*}$, some character has nonzero positive-energy projection below $-\log r/h$. Density gives a word meeting it, so a ratio test must eventually fail for that character at $r$. The open-set argument just given supplies an exponential lower bound with base greater than $r$ for this fixed word in the phase average. The term is included for all sufficiently large $n$, giving the lower bound in (18). When $e^{-hm_*}=0$ the upper bound suffices. Formula (18) is an exact reduction. It gives no reason by itself for the root to be strictly smaller than one.

### Which finite data give these numbers

Use the actual trajectory of the selected refinement. For each fixed $n$, only finitely many point configurations are used in (18). At a fixed physical period large enough for the configurations to lie strictly inside it, choose nearest sites, and lags converging to $s,h$. With integer $s,h$ in the construction's physical units the mesh denominators even give exact lags. Ordered separated words stay separated for small mesh. The microscopic reflection, conjugation and translation identities apply eventually to the finite token set. The fixed-period point convergence therefore gives the raw joint functions at the indicated sites, and the volume refinement then gives the unselected $S$. No limit of absolute coincident Euclidean variances is required.

At each fixed finite regulator the insertions are continuous on compact link products and depend on finite stencils. Stone–Weierstrass gives uniform polynomial approximations on these stencils, since matrix coefficients and conjugates of a faithful representation separate points. Average over the finitely many vertex groups to keep gauge invariance. Degree does not increase. For each finite family with supremum norms bounded by $B_0$, an error $\delta$ on the full tested functions changes each true two-sided raw correlation by at most $2B_0\delta+\delta^2$. One can make this vanish at each prescribed mesh limit even when $B_0$ grows. For the approximating polynomials, (9) bounds each correlation error by $e^\gamma-1$ times the product of the two hatted norms, bounded in turn using (9) and the true suprema. Choose Taylor orders to make this error tend to zero before taking the refinement. This proves that the same (18) uses the finite Gram matrices in Section 3. It is an existence statement for approximants. Continuity alone gives neither a computable modulus for the submitted tokens nor a uniform polynomial degree for their approximations.

The order here is finite tests, full mesh limit at fixed period, the given volume refinement, and only then large $n$ in (18). No replacement by a single diagonal was used. The unresolved input is a strict dynamical upper bound on the root in (18) or the corresponding signs. The argument tests a common gap for all supported characters of one hierarchy, a sufficient condition stronger than finding one admissible gapped phase.

### One finite-rank transfer for all the chosen point words

There is a second route that needs no bound on a token's coincident variance or supremum norm. It retains exact integrals in small marked slabs. Choose units so physical periods $P$ are the integers appearing in the November lattice convention. Set $D=1/a_t$, $\ell=P D$, and fix $q$ to be the first inverse mesh after 1. The trajectory makes $q\ge3$ odd, with $q\mid D$ at every later cutoff and $4\mid P$. Restrict the countable point words in Section 7 to the open band

```math
 \left(\frac12-\frac{1}{2q},\,\frac12+\frac{1}{2q}\right).
```

They remain total by the same holomorphic uniqueness argument applied in that band. Use integer physical lags $s,h$, so that every $s+kh$ is an integer. At each cutoff put $u=D/q,\ v=(D-u)/2$. The mark for a fixed word fits in the central $u$-step slab for large $D$ by finite stencil support. Let $A_i$ be its exact integrated Wilson kernel in that slab. Replace unmarked temporal kinetic weights **outside** the central slab of each unit interval by the Taylor weights of Theorem 2. One physical time unit then has transfer and marked matrices

```math
 T=K_n^v K^u K_n^v,\qquad T_i=K_n^v A_i K_n^v .
```

The transfer is positive and all matrices act through $\operatorname{ran}K_n$, of finite dimension. The choice of truncation below is independent of the words and their raw normalization. This is a periodic, time-inhomogeneous regulator with a one-unit transfer, not a replacement of the full Wilson trajectory by a homogeneous lattice action.

To compare the normalized periodic raw pairings let $Z=\operatorname{Tr}K^\ell$, $\widehat Z=\operatorname{Tr}T^P$, and $p=Pq$. With $\|A\|_{S_p}=(\operatorname{Tr}|A|^p)^{1/p}$, set

```math
 M_i=\|A_i\|_{S_p}^p/Z
     =\operatorname{Tr}[(A_i^*A_i)^{p/2}]/Z .
```

Since $up=\ell$, $M_i$ is a genuine Wilson return at the **same** period and bare coupling. Its alternating reflected copies of the word are strictly separated at fixed $P,q$, so the fixed-period point theorem bounds $M_i$ in the mesh limit. No uniform bound on this growing order as $P\to\infty$ is being used.

The pointwise kernel inequality of Theorem 2 gives
$\|K-K_n\|_{S_\ell}\le\eta\|K\|_{S_\ell}$ and $\|K_n\|_{S_\ell}\le\|K\|_{S_\ell}=Z^{1/\ell}$ by expanding the even cyclic traces. For $0\le t\le P-2$, compare the pairing
$\operatorname{Tr}(T^{P-2-t}T_i^*T^t T_j)/\widehat Z$
with the exact Wilson pairing. Telescope every replaced step. In each term of the numerator use trace Hölder with exponents $p,p$ for the two observed slabs and $\ell$ for each unobserved step, since $2/p+(\ell-2u)/\ell=1$. Also $(1-\eta)^\ell Z\le\widehat Z\le Z$ by pointwise comparison. The absolute error is at most

```math
 \big[(\ell-2u)\eta+(1-\eta)^{-\ell}-1\big](M_i M_j)^{1/p}.
```

With the logarithmic Wilson coupling, $n=O_G(1+\log\ell)$ suffices for $\ell\eta\to0$. Thus one sequence of finite-rank transfers reproduces every fixed pairing in (18), taking the prescribed order of limits. No tiny coefficient multiplying an uncontrolled coincident moment is needed. The exact spatial integrals and the central marked slab integrals remain to be evaluated if numerical values are desired.

## 8. A sharp spectral bound for the periodic raw sign

This gives a spectrum-only test on the spatial matrices from Section 2. It allows almost degenerate levels, high thermal ranks and arbitrary slab insertions. It does not require a periodic state close to its ground state. The test is sufficient for the vacuum gap and stronger than the corresponding assertion for fixed local fields.

### An assignment inequality

Let $Y$ be a rectangular complex matrix and $c_{ji}\ge0$ a table of numbers of the same shape. A partial matching $\mathcal M$ selects entries with at most one in each row and each column. Then

```math
 \left(\sum_{j,i}c_{ji}|Y_{ji}|^2\right)^2
 \le \left(\max_{\mathcal M}\sum_{(j,i)\in\mathcal M}c_{ji}^2\right)
              \operatorname{Tr}[(Y^*Y)^2] .
 \tag{19}
```

The coefficient is optimal. The argument also works for arbitrary real $p>1$ with conjugate exponent $q=p/(p-1)$, replacing the square on the left by the $q$ power, $c^2$ by $c^q$ and the last factor by $(\operatorname{Tr}[(Y^*Y)^p])^{q/p}$.

**Proof.** By the linear assignment dual choose $u_i,v_j\ge0$ with $u_i+v_j\ge c_{ji}^q$ and $\sum u_i+\sum v_j=\max_{\mathcal M}\sum c_{ji}^q$. To check the integrality used here, the linear relaxation gives row and column sums at most one. Each substochastic rectangle $H$ embeds into a doubly stochastic square by placing its row and column deficits on the two off-diagonal blocks and $H^{\rm T}$ on the last block. A doubly stochastic matrix is a convex combination of permutations, by repeatedly removing the minimum weight on a perfect matching of its support, which exists by the row and column sums and Hall's theorem. Project back to the original rectangle and apply ordinary finite linear-program duality.

In the matrix Hilbert space with Hilbert–Schmidt inner product set
$\mathcal D(Y)=\operatorname{diag}(v)Y+Y\operatorname{diag}(u)$.
Write a singular value decomposition $Y=\sum_k\sigma_k R_k$ where $R_k=b_k a_k^*$ with the two families orthonormal. In the span of the $R_k$ the compression of $\mathcal D$ is diagonal with entries

```math
 d_k=\langle b_k,\operatorname{diag}(v)b_k\rangle+
     \langle a_k,\operatorname{diag}(u)a_k\rangle .
```

In particular $\sum_k d_k\le\sum u_i+\sum v_j$. The compression of $\mathcal D^{1/q}$ is at most the $1/q$ power of this diagonal matrix. For a direct verification, compress $(\mathcal D+tI)^{-1}$ to this span. The result dominates the inverse of the compression, by maximizing $2\operatorname{Re}\langle x,y\rangle-\langle y,(\mathcal D+tI)y\rangle$ first over the full space and then over the span. Subtract $t$ times this inequality from the identity and integrate with the positive weight proportional to $t^{1/q-1}$ on $(0,\infty)$, using the scalar integral for $x^{1/q}$ in terms of $x/(x+t)$. Hence

```math
 \sum c_{ji}|Y_{ji}|^2 \le \langle Y,\mathcal D^{1/q}Y\rangle
 \le \sum_k \sigma_k^2 d_k^{1/q}
 \le \left(\sum_k\sigma_k^{2p}\right)^{1/p}\left(\sum_k d_k\right)^{1/q}.
```

This proves the inequality. Equality follows by setting $|Y_{ji}|^2=c_{ji}^{q-1}$ on a maximizing matching and zero elsewhere. $\square$

### Application to a periodic Wilson transfer

At one regulator use the exact $K$, normalize its norm to one and normalize every inserted step by the same scalar. Write $\ell$ for the time circumference in steps, $Z=\operatorname{Tr}K^\ell$, and
$\omega_i=\lambda_i^\ell/Z$ for its Gibbs probabilities, with every positive eigenvalue counted with multiplicity. For a bounded gauge-invariant mark strictly inside a slab of $w$ steps let $A$ be its integrated kernel with half spatial weights at each boundary. Then $A=K^w$ for the unit mark. Conjugate reflection gives $A^*$ and

```math
 C_A(t)=Z^{-1}\operatorname{Tr}\big(K^{\ell-2w-t}A^*K^t A\big).
```

This is the raw pairing of a positive-time mark supported in $(0,w)$ and its reflection, translated by the additional lag $t$. Let $s_0,h_0$ be positive integer lags, $b=2w+s_0$, and choose $d>0$ integral with $\ell>2b+d,\ \ell>b+2h_0$. Define

```math
 B=A^*K^{s_0}A,\qquad
 F_4(A)=Z^{-1}\operatorname{Tr}\big(K^{\ell-2b-d}B K^d B\big).
 \tag{20}
```

This is a nonnegative periodic four-mark correlation with all four marks in disjoint intervals. It uses short separations $s_0,d$ and a final long unmarked arc. It is not an absolute fourth moment at coincident insertions.

Use $g(x)=[(1-x)(x-r)]_+$ on $x\ge0$, where $[z]_+=\max(0,z)$. Form the number

```math
 \mathcal W(K)=\sup_{\mathcal M}
       \sum_{(j,i)\in\mathcal M}
       \omega_i\,g\!\left((\lambda_j/\lambda_i)^{h_0}\right)^2.
 \tag{21}
```

Take the supremum over **finite** partial matchings between two copies of the positive spectrum. Only upward energy changes in $(0,-\log r/(a_t h_0))$ contribute. A single possible target cannot be counted repeatedly for many initial states.

**Theorem 5.** With the raw combination of Section 3,

```math
 \mathcal R(A)\ \ge -\sqrt{\mathcal W(K)\,F_4(A)} .
 \tag{22}
```

Moreover $\mathcal W(K)$ is the supremum of $[-\mathcal R(A)]_+^2/F_4(A)$, taking $0/0=0$, over all bounded gauge-invariant slab marks when $w\ge3$. The sharpness assertion allows marks depending on the entire spatial slice and the regulator.

**Proof.** In the transfer eigenbasis put

```math
 X_{ji}=\lambda_j^{s_0/2} A_{ji}\lambda_i^{-b/2},\qquad
 Y_{ji}=\omega_i^{1/4}X_{ji}.
```

Only positive eigenvalues matter, since all external powers of $K$ are strictly positive powers. The expansion of each raw correlation converges absolutely by the bounded kernel and the trace powers. In particular

```math
 [-\mathcal R(A)]_+\le
 \sum_{j,i}\sqrt{\omega_i}\,g((\lambda_j/\lambda_i)^{h_0})\,|Y_{ji}|^2 .
```

In (19) the maximum weight is now (21). Also

```math
 \operatorname{Tr}[(Y^*Y)^2]=
 Z^{-1}\sum_{i,k}\lambda_i^{\ell/2-b}\lambda_k^{\ell/2-b}|B_{ik}|^2
 \le F_4(A).
```

The last inequality pairs $i,k$ and $k,i$ and applies arithmetic-geometric mean to $\lambda_i^{\ell-2b-d}\lambda_k^d$ and its transpose. For infinite matrices one can work on finite sets of columns, take a growing row cutoff using convergence of their Gram entries, then increase the column set by monotone convergence of the displayed sums. This proves (22).

For any finite matching supported on positive scores, choose
$|A_{ji}|^2=g((\lambda_j/\lambda_i)^{h_0})\lambda_i^b\lambda_j^{-s_0}$
on its entries and zero elsewhere. Then $B$ is diagonal, the retained raw contributions are all negative, and both $-\mathcal R(A)$ and $F_4(A)$ equal the matching sum. Such a finite matrix really is attained by a Wilson mark. Let $\varphi_i$ be continuous gauge-invariant eigenfunctions for the listed positive eigenvalues, continuous by the kernel formula. At two successive interior slices $X,Y$, with $l_1,l_2\ge1$ unmarked steps on the two sides and $l_1+l_2+1=w$, insert

```math
 \frac{\sum_{ji}\lambda_j^{-l_1}A_{ji}\lambda_i^{-l_2}
                  \varphi_j(X)\overline{\varphi_i(Y)}}{K(X,Y)} .
```

The denominator is strictly positive and continuous on the compact product. The numerator is a finite sum. Integrating the marked step cancels the denominator and the two outer powers give the desired matrix. This division uses the **gauge-averaged** one-step kernel, with a mark invariant on both slices separately. $\square$

### From the finite spatial bootstrap to (21)

The score only depends on the normalized Gibbs probabilities. Put $p=h_0/\ell\in(0,1)$, let $G_*=(1-r)^2/4$, and define $f_p(x,y)=x\,g((y/x)^p)^2$ for $x>0$, with value zero at $x=0$. On its active region $r^{1/p}<y/x<1$, differentiation gives

```math
 |\partial_x f_p|\le G_*^2+2p G_*(1-r),\qquad
 |\partial_y f_p|\le 2p G_*(1-r)\,r^{-(1-p)/p}.
```

These are coordinatewise Lipschitz bounds everywhere by continuity and the zero extension. For another probability list $\widehat\omega$ indexed with the same multiplicities and zeros as necessary,

```math
 |\mathcal W(\omega)-\mathcal W(\widehat\omega)|
 \le [G_*^2+2pG_*(1-r)(1+r^{-(1-p)/p})]\,
      \|\omega-\widehat\omega\|_1 .
 \tag{23}
```

This follows first on each matching, using injectivity on both sides, then by taking the supremum.

Let $\widehat\omega$ be the normalized $\ell$-th powers of the ordered eigenvalues of $J_L$ in Section 2. Then

```math
 \|\omega-\widehat\omega\|_1
 \le 2\big[1-(1-\eta)^\ell e^{-2\ell\alpha}\big].
 \tag{24}
```

Indeed $K_n\le K$ gives ordered eigenvalue domination. Its pointwise kernel lower bound gives $\operatorname{Tr} K_n^\ell\ge(1-\eta)^\ell\operatorname{Tr}K^\ell$ by a cyclic integral. Multiplying $J_L$ by $e^{-\alpha}$ times the spatial partition function, including the common scalar if $K$ was normalized, makes each eigenvalue at most the corresponding one of $K_n$ and at least $e^{-2\alpha}$ times that eigenvalue. Thus the dominated unnormalized weights lose at most the bracketed fraction of their original total. Normalization costs at most twice the lost fraction in $\ell^1$.

At fixed physical period $P$, $p\to h/P>0$. The constant in (23) can grow exponentially in $P$, which is why (23)–(24) are used at fixed period first. For the November trajectory write $D=1/a_t$ and $\ell=P D$. Since $\beta=O_G(1+\log D)$ and $M,m=O(\ell^3)$, one can take $n,N=O_G(1+\log\ell)$ so $\ell(\alpha+\eta)\to0$. The direct spatial polynomial option in Section 2 also works. Every required spatial integral then involves finitely many Haar coefficients on each link. The dimension per link is bounded by a fixed polynomial in $n$ by counting monomials in the fixed representation. The tensor product dimension across a growing slice still grows very rapidly.

**A sufficient challenge on the actual static matrices.** Choose fixed integer physical $s,h>0$, a group-dependent $r<1$ with $r>0$, and the same hierarchy as Section 7. It would suffice to prove

```math
 \lim_{P\to\infty\ {\rm in\ the\ refinement}}\,
          \limsup_{D\to\infty}\mathcal W(\widehat\omega_{P,D})=0,
 \qquad h_0=hD .
 \tag{25}
```

In fact for each fixed word, or its fixed translate by $kh/2$, choose $w$ to be an integer physical width times $D$ containing its support strictly in the interior and choose $d=D$. For large $P$, (20) is a four-word return at **fixed** physical positions on a bounded patch. It has a finite iterated limit by the November hypotheses in Section 7, including in the case of large renormalization factors on the individual marks. Equations (22)–(24) now give all the unselected raw signs, then (17) gives the gap in every supported phase. A single vanishing liminf over the refinement suffices by convergence of those fixed correlations. Conversely, failure of (25) does not imply gaplessness in the physical theory. Its maximizing marks can move out of the local field space as the lattice grows.

No estimate showing (25) for the retained Wilson matrices is obtained here. The advantage of (25) over a uniform absolute energy threshold is that it ignores arbitrarily close splittings and uses the available multiplicities. The price is that it tests arbitrary matrix transitions even when locality would forbid them in the continuum.

### Two tests of the criterion

Take $a_t=h_0=1,r=1/2,\ell=P\in4\mathbb N$. The following are abstract positive transfer examples, with no claim that they arise from the Wilson action.

* Set $N=4^P$. Take eigenvalues $1$, $1/4$ with multiplicity $N$, and $3/16$ with multiplicity $N$. The vacuum ratio is $1/4$, yet (21) equals $1/(256(2+(3/4)^P))\to1/512$. The entire middle band can be paired with the upper energy band. For an entrywise strictly positive realization use $K=xI+(a-x)Q+(1-a)J$, with $a=1/4,x=3/16$, $J$ projection onto constants and $Q$ averaging within $N$ pairs and one singleton.
* Set $N=P,\ a=1-P^{-2},\ x=3/4$. On $N+1$ sites use $K=aI+(1-a)J+(x-a)vv^*$ where $v=(1,-1,0,\ldots)/\sqrt2$. All entries are strictly positive. The eigenvalues are $1,a$ with $a$ repeated $N-1$ times, and $x$ once. Nearly all initial Gibbs weight has access to a transition toward $x$ in the forbidden interval. Only one copy of $x$ is available in a matching, and only one top state can be matched toward $a$. Thus $\mathcal W\le2G_*^2/(1+(N-1)a^P)\to0$, even though the vacuum ratio tends to one. Counting all initial states with a possible target would lose this distinction.

The exact check also tests (19) on 30 integer matrix pairs of sizes 2 through 6. For the six-level transfer $(1,5/6,3/4,2/3,1/2,1/4)$, $\ell=24,w=3,s_0=d=2,h_0=1,r=1/2$, all 720 permutations give a maximum in $[0.00390140880236,0.00390140880237]$. The script verifies (22) on nine rational marks and verifies attainment exactly using the squared moduli on a maximizing matching.

## 9. A strict deficit at one transfer ratio would already give a gapped phase

Vanishing in (25) is unnecessarily strong if the goal is to find **one** admissible vacuum with a gap. There is a weaker single-window test. Use the [observable phase law](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Phases.lean) of the same November comparator, specifically its separation of characters and the limit of a finite train of translated point clusters, each optionally reflected and conjugated. This limit is taken after mesh and volume limits. No phase concentration at finite volume is needed.

Let $m_\chi$ be the infimum of the positive spectrum in that phase. Use fixed positive integer physical lags $s,h$ and let

```math
 y_0=\frac{1+r}{2},\quad E_0=-\frac{\log y_0}{h},\quad
 \Gamma(\chi)=\sup_{E\in\operatorname{spec}H_\chi} g(e^{-hE}),
 \qquad
 W_*=\liminf_{P\to\infty\ {\rm in\ the\ refinement}}\,
          \liminf_{D\to\infty}\mathcal W(\widehat\omega_{P,D}).
```

The static matrices use the logarithmic truncations of Section 8. The trivial upper bound is $G_*^2=(1-r)^4/16$.

**Theorem 6.** Under these reconstruction and phase hypotheses,

```math
 G_*^2\,\pi\{\chi:m_\chi\le E_0\}
 \ \le\ \int \Gamma(\chi)^2\,d\pi(\chi)
 \ \le\ W_* \ \le\ G_*^2 .
 \tag{26}
```

In particular, any strict bound $W_*\le w_*<G_*^2$ would give positive phase probability at least $1-w_*/G_*^2$ of $m_\chi>E_0$, and at least one phase with

```math
 m_\chi\ \ge\
 -h^{-1}\log\!\left(y_0-\sqrt{G_*-\sqrt{w_*}}\right).
 \tag{27}
```

The conclusion for one phase does not imply a gap in every phase or identify that phase with the comparator's selected character. No strict upper bound for the Yang–Mills value of $W_*$ is claimed.

**Proof.** Write $C_{\chi,F}(s)=\|e^{-sH_\chi/2}v_\chi(F)\|^2$ for a finite linear combination of positive-time point words. Let $a_{\chi,F}=-\mathcal R_\chi(F)$. The two quantities are continuous in $\chi$. Since $e^{-sH_\chi/2}$ has dense range, (17) and bounded spectral calculus imply

```math
 \Gamma(\chi)=\sup_F \frac{[a_{\chi,F}]_+}{C_{\chi,F}(s)}
```

with zero for a zero denominator. It suffices to take a countable list of rational complex linear combinations of the words in Section 7. The multiplier being optimized here is the **signed** function $(1-x)(x-r)$ with $x=e^{-hE}$, followed by positive part of the supremum. This gives precisely the nonnegative $g$ above. In particular $\Gamma$ is measurable.

We first extract from the lattice an inequality for phase-dependent coefficients. Suppose $F_1,\ldots,F_J$ are fixed finite word combinations, $p_i(\chi)$ are finite linear combinations of products of phase signatures of separated words and their conjugates, and
$V_\chi=\sum_i p_i(\chi)F_i$. Then

```math
 \left[\int a_{\chi,V_\chi}\,d\pi(\chi)\right]_+^2
 \le W_* \int C_{\chi,V_\chi}(s)^2\,d\pi(\chi).
 \tag{28}
```

To prove this, write every coefficient as a sum of monomials, padding them with empty words to a common length $k$. At a large integer separation $R$, replace each monomial multiplying $F_i$ by adjoining its $k$ marker words to $F_i$ on the positive side. Place marker $l$ at time shift $lR-s/2$, using the reflected word if the factor is conjugated. The finite sum with scalar coefficients is a single slab mark $A_R$. For large $R$ all sites within each term are distinct and positive in time. Use width $w_R=kR+w_1$ in physical units, with a fixed sufficiently large integer $w_1$, and $d_R=R-2w_1-s>0$. At the lattice these widths and lags are multiplied by $D$. Points at nonintegral times are approached by nearest sites as in Section 7.

For fixed $R$, apply (22), then take the mesh limit at fixed period and the specified volume refinement. All the returns in the inequality use separated words. Equations (23)–(24) justify the two liminfs on the spectral side because the other quantities converge and $F_4$ is nonnegative. Next take $R\to\infty$. In the raw pairing at $s$, shifting the whole configuration by $-s/2$ places the outer markers at shifts $-kR,\ldots,-R,R,\ldots,kR$. The central cluster is the reflected and shifted pair of detecting words. At $s+h$ or $s+2h$ the right markers have a fixed extra shift, which does not change their phase signatures by translation invariance. Thus the train law gives the phase integral of the corresponding pair weighted by $\overline{p_i}p_j$.

In (20) the second copy of the whole reflected pair is displaced from the first by
```math
 (2w_R+s)+d_R=(2k+1)R.
```
The two blocks of $2k+1$ clusters therefore concatenate into **one** consecutive train. The same law gives the phase integral of $C_{\chi,V_\chi}(s)^2$. This avoids assuming uniform convergence of a phase-clustering limit as $R$ varies. Expanding the finite sums proves (28).

The signatures are continuous, separate characters and include the constant one. Their self-adjoint polynomial algebra is uniformly dense in the continuous functions on the compact phase space. Those functions are dense in $L^4(\pi)$. The finite Gram entries of $C$ and $\mathcal R$ are bounded continuous functions of the character, so $L^4$ convergence of the coefficient vectors implies $L^2$ convergence of the two quadratic forms. Thus (28) also holds for arbitrary bounded measurable coefficients.

From the first $J$ elements of the countable word-combination list, retain at each character those with $C_{\chi,F_i}(s)\ge1/J$, and let $z_J(\chi)$ be the largest positive-part ratio among them, zero if there is none. Break ties by the first index. On the measurable pieces where $z_J>0$, use just the maximizing $F_i$ times $\sqrt{z_J/C_{\chi,F_i}(s)}$. Use zero elsewhere. These are bounded measurable coefficients, and for the resulting detector $C_{\chi,V_\chi}(s)=z_J$, $a_{\chi,V_\chi}=z_J^2$. Equation (28) implies $\int z_J^2\,d\pi\le W_*$, including when this integral vanishes. Monotone convergence as $J\to\infty$ proves the middle bound of (26).

For the first bound use Poincaré covariance. The joint spectral support is invariant under the dual Lorentz action by covariance of translations and uniqueness of Fourier transforms of finite coefficient measures. A nonzero point of the closed forward cone with energy below $E$ can be boosted to energy $E$. Thus every $E>m_\chi$ is in the phase energy spectrum when $m_\chi$ is finite, and the endpoint follows by closure. It follows that

```math
 \Gamma(\chi)=
 \begin{cases}
 G_* & m_\chi\le E_0,\\
 [G_*-(y_0-e^{-hm_\chi})^2]_+ & m_\chi>E_0 .
 \end{cases}
```

This proves (26). If $W_*\le w_*<G_*^2$, some phase has $\Gamma^2\le w_*$ by the averaged bound. Inverting the second branch gives (27). $\square$

**Nontriviality of the phase in this implication.** The November [short-distance data](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean) include a phase comparison for any fixed list of labels, via [PhaseBound](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FieldMeasurements.lean). At separation $t$ the difference of any two grade-four trace pairings, multiplied by $t^8$, is $O(t^{1/2})$ by taking the exponent parameter $1/2$. This is still negligible after multiplying by $\log^2(1/t)$. Subtracting the phase's own one-point function only changes a constant, by translation invariance and the unit law. The positive trace coefficient $3\dim\mathfrak g/\pi^4$ in the selected [TraceTest](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean) consequently persists in every phase. If the vacuum spanned the entire phase Hilbert space, every connected two-point function would vanish. Each phase in (26) therefore has a nonzero orthogonal complement to its unique vacuum and some finite positive spectral weight. This observation transfers a specific leading coefficient. It does not certify all perturbative identifications independently.

**The unresolved dynamic question.** For a given group, can a fixed $h,r$ be found for which the supremum (21) on the actual retained Wilson matrices stays strictly below its trivial ceiling along a suitable sequence of periods after mesh removal? The proof explains exactly how such a deficit would rule out the possibility that every phase is gapless. Neither the finite truncation error bounds nor the matching inequality prove that deficit. In particular strictness at each finite matrix, even if exact, need not persist in either limit.

## 10. A test using only every $B$-th eigenvalue

An amplification of (26) eliminates the assignment problem from a sufficient test. In this section only, index the eigenvalues in descending order **starting at $i=1$**, retaining all multiplicities. For the finite spatial moment matrix $J_L$ write those eigenvalues as $z_i$, continued by zeros. Let $\widehat\omega_i=z_i^\ell/\sum_j z_j^\ell$. Set

```math
 \Delta_B(i)=a_t^{-1}\log(z_i/z_{Bi}),\quad i\text{ with }z_i>0,\qquad B=2,3,\ldots .
```

A zero denominator means $+\infty$. This compares two levels at a fixed multiple of the original rank. No choice of zero of the energy enters.

**Theorem 7.** On the same ordered limits and with the same logarithmic truncations as Theorem 6, for every fixed $B\ge2,\ u>0$,

```math
 \limsup_P\limsup_D \sum_i\widehat\omega_i\,\mathbf1_{\{\Delta_B(i)\ge u\}}
 \ \le\ \pi\{\chi:m_\chi\ge u\}.
 \tag{29}
```

Consequently for any fixed physical $t>0$,

```math
 \limsup_P\limsup_D
 \left(1-\frac{\sum_i z_i^{\ell-t/a_t} z_{Bi}^{\,t/a_t}}
                 {\sum_i z_i^\ell}\right)
 \ \le\ \int(1-e^{-tm_\chi})\,d\pi(\chi).
 \tag{30}
```

The expression on the left of (30) is defined at periods $P>t$. Either left side being strictly positive would give a gapped, nontrivial phase. In particular the test in (30) uses no proposed value of the gap. The lower bound on the left needed to apply it is open.

### Proof by multiple detectors

Fix $h=1$ in the chosen physical units, $r=e^{-hu}$. For any integer $k\ge0$ use the polynomial

```math
 p_k(x)=\frac{(1-x)^{2k+1}(x-r)}{(1-x_k)^{2k+1}(x_k-r)},\qquad
 x_k=r+\frac{1-r}{2k+2}.
```

Its positive part is supported between $r$ and 1, has maximum 1 at $x_k$, and is Lipschitz on $[0,\infty)$. For $k=0$ this is the negative of the original three-time multiplier, normalized by $G_*$. In general replace $-\mathcal R$ by the finite linear combination $a_k$ of raw correlations at $s+jh$ with coefficients of $p_k$. Only finitely many extra lags are required at fixed $k$. The energy $E_k=-h^{-1}\log x_k$ increases to $u$.

Fix an integer $J\ge1$. Use $J$ detectors $A_\alpha$ of common slab width $w$. Let $\mathcal W_{k,J}$ denote (21) with score $[p_k]_+$, with **$J$ copies of each source and one of each target**, and with the sum divided by $J$. Its trivial upper bound is 1. Apply (19) to the single rectangular matrix with columns $(\alpha,i)$ given by juxtaposing the $Y$'s of Theorem 5. This gives

```math
 \left[\sum_\alpha a_k(A_\alpha)\right]_+^2
 \le J\mathcal W_{k,J}(K)
 \sum_{\alpha,\beta} Z^{-1}\operatorname{Tr}
 \left(K^{\ell-2b-d} B_{\alpha\beta} K^d B_{\beta\alpha}\right),
 \qquad B_{\alpha\beta}=A_\alpha^* K^{s_0} A_\beta .
 \tag{31}
```

Here $a_k$ uses the corresponding lattice lags. The Gram comparison uses arithmetic-geometric mean as before, pairing the term $(\alpha,i;\beta,j)$ with $(\beta,j;\alpha,i)$. All summands are nonnegative. At sufficiently large periods all powers in the finitely many raw pairings are positive. Equations (23)–(24) still give convergence of the spectral score at fixed $P$. Indeed the normalized matching can use an input coordinate at most $J$ times and an output at most once, and the coordinatewise Lipschitz proof applies to $[p_k]_+^2$ on the same compact ratio interval.

Apply the same consecutive trains as in (28) to all $J$ detectors, padding marker lengths to a common value. In each four-mark term the second central pair has the reversed detector indices. The train limit is the integral of the squared modulus of the phase Gram entry. We obtain

```math
 \left[\int\sum_\alpha
  \langle y_{\alpha,\chi},p_k(e^{-hH_\chi})y_{\alpha,\chi}\rangle\,d\pi\right]_+^2
 \le J\left(\liminf_P\liminf_D\mathcal W_{k,J}(\widehat\omega)\right)
       \int\sum_{\alpha,\beta}
         |\langle y_{\alpha,\chi},y_{\beta,\chi}\rangle|^2\,d\pi ,
 \tag{32}
```

where $y_{\alpha,\chi}=e^{-sH_\chi/2}v_\chi(V_{\alpha,\chi})$. As in (28), bounded measurable coefficients in a fixed finite word list are allowed.

If $m_\chi\le E_k$, the spectral subspace where $p_k(e^{-hH_\chi})>1-\epsilon$ is infinite dimensional for every $0<\epsilon<1$. Indeed the spectrum includes an interval immediately above $E_k$ by Lorentz covariance. Countably many disjoint open subintervals there have mutually orthogonal nonzero projections. Thus one can approximate $J$ orthonormal vectors in that subspace by the countable dense list of Section 7, after the heat factor. For each such character one can find a tuple with diagonal scores $>1-\epsilon$ and every Gram entry within $\epsilon$ of the identity, by starting in the band with threshold $1-\epsilon/2$.

To use only the finite lists in (32), enumerate countable candidate tuples. On the set $m_\chi\le E_k$, select the first successful tuple among the first $L_0$, using zero elsewhere. These are bounded measurable coefficients on a finite list because all test entries are continuous. The mass condition is measurable, for instance by the spectral supremum argument of Section 9 applied to the new score. The probability $a$ of success tends to $\pi\{m_\chi\le E_k\}$ as $L_0\to\infty$. The left side of (32) is at least $J^2(1-\epsilon)^2 a^2$ and the integral on the right is at most $a[J(1+\epsilon)^2+J(J-1)\epsilon^2]$. First let $L_0$ increase and then $\epsilon\downarrow0$ at fixed $J$. This proves

```math
 \pi\{m_\chi\le E_k\}\ \le\
 \liminf_P\liminf_D\mathcal W_{k,J}(\widehat\omega).
 \tag{33}
```

Now consider the finite matrix alone. For a source with $\Delta_B(i)\ge u$, a positive-score target must have $j<Bi$. Since the weights decrease, $\widehat\omega_i\le\widehat\omega_{\lceil j/B\rceil}$. All matched targets are distinct. Their total contribution from such sources, **before** division by $J$, is at most $\sum_{j\ge1}\widehat\omega_{\lceil j/B\rceil}=B$. The remaining sources have at most $J$ copies each. It follows that

```math
 \mathcal W_{k,J}(\widehat\omega)
 \le 1-\sum_i\widehat\omega_i\mathbf1_{\{\Delta_B(i)\ge u\}}+B/J .
```

Combine this with (33), let $J\to\infty$ **after** both regulator limits and then $k\to\infty$. Since $E_k\uparrow u$ strictly from below one obtains (29), including the possible endpoint atom at $u$. Finally approximate $1-e^{-t x}$ from above by finite positive linear combinations of the threshold indicators with an arbitrarily small additive constant, uniformly on $0\le x\le+\infty$. Apply (29) to this finite list and remove the approximation to obtain (30). $\square$

**A limitation of the easy rank estimate.** With $\alpha=t/P$, the fraction in (30) is $\sum_i\widehat\omega_i^{1-\alpha}\widehat\omega_{Bi}^\alpha$. Hölder and monotonicity give an upper bound $B^{-\alpha}$, so the deficit is at least $1-B^{-t/P}$. This goes to zero for every fixed $B$. Taking $B$ exponential in $P$ here would invalidate the order of quantifiers in (33). The missing gain cannot be obtained by that substitution.

### Relativistic calibration

Consider a free scalar on a spatial three-torus of physical period $P$ at inverse temperature $P$, with the vacuum energy subtracted. In the first example let the mass be $c/P$, $c>0$. A particle in momentum mode $k\in\mathbb Z^3$ has energy $\epsilon_k/P$, where $\epsilon_k=(c^2+4\pi^2|k|^2)^{1/2}$. A Fock state $n$ with finite occupation list has Gibbs probability proportional to $e^{-\sum_k n_k\epsilon_k}$. The normalization is finite by exponential decay in $|k|$, and the entire ordered probability list is independent of $P$. Thus $\Delta_B(i)\to0$ for each fixed rank and factor. Dominated convergence gives zero in (30) for this family. Its infinite-volume, zero-temperature local scalar two-point limit is massless. In the image representation in four Euclidean dimensions the nonzero period images contribute $O_c(P^{-2})$ at any fixed separated point by scaling and exponential decay at mass $c$ on the unit lattice of images. The zero image converges to the massless covariance.

The same family saturates the multiple-detector score for every fixed $J,k$ of (33). Leave all nonzero momentum occupations unchanged. Send zero-mode occupation $n_0$ of source copy $\alpha\in\{0,\ldots,J-1\}$ to $Jn_0+\alpha+\lfloor P E_k/c\rfloor$, where $E_k$ here denotes the score-maximizing energy in Section 10. These assignments are injective. For each fixed input the energy difference tends to $E_k$, so the normalized matching score tends to one by dominated convergence, with finite subsets exhausting the countable source set. To avoid any ambiguity, the momentum index in this paragraph's assignment is unrelated to the polynomial index of (33).

For a scalar of fixed mass $m>0$, the Gibbs probability of the vacuum tends to one. Indeed $\sqrt{(Pm)^2+4\pi^2|k|^2}\ge(Pm+2\pi|k|)/\sqrt2$ makes the sum of one-particle Boltzmann factors vanish and hence the excited Fock probability vanish. For any fixed $B\ge2$, the $B$-th energy tends to $m$, by testing finitely many distinct one-particle momenta and using the lower bound $m$. The deficit in (30) tends exactly to $1-e^{-tm}$. Both examples test the spectral logic independently of any gauge dynamics.

The accompanying code checks finite versions with geometric eigenvalue lists $z_i=q^{i-1}$ of length $P^2$, $B=2$, $t=a_t=1$. At $P=32$, $q=P/(P+1)$ gives a deficit in $[0.04751434,0.04751435]$ and $q=1/2$ gives one in $[0.5000000000,0.5000000001]$. The first family has a strictly positive deficit at every finite period and a vanishing limiting deficit. The code also optimizes the duplicated-source matching on six levels at three scores and up to eight copies by dynamic programming over target subsets.

## 11. Independent challenges

1. Given only (1), derive (2) without invoking a representing probability measure. Track both the degree of each square root and the degree of the identities. Try replacing per-link degree by a cutoff on total support. Locate where this changes the proof.
2. For a spatial graph with nontrivial stabilizers verify (6) on the gauge-invariant space. Separately justify pointwise kernel domination and operator order. Test the formula when the truncation has rank one.
3. For a periodic lattice allow a test to involve temporal links. Derive (9) and (10) without replacing the thermal trace by a vacuum expectation. Check the excited-state exchange example before extrapolating (6).
4. In (13) select any finite number of arbitrarily distant links and any number of tests of degree at most $D_0$ **after multiplication**. Verify all their mixed moments agree, then test $Q_c$ just outside that budget. Explain why the comparison satisfies only the specified reflection symmetries and where its law differs from Wilson.
5. Prove (19) independently for a rectangular array, then verify the sharpness construction of (22) on the gauge-projected kernel. In particular test many initial states sharing one target, where omitting the injection constraint would give a weaker bound.
6. In (28) verify the placement of a monomial of length two, its reflected copy and the second pair. Check each separation limit against the single train in the November statement, including characters with zero individual probability.
7. In (31)–(33) keep the detector count fixed through both regulator limits, and verify the use of the reversed detector indices in the four-mark train. Recheck (29) for a spectrum with a macroscopically degenerate initial band.
8. On a genuine weak-coupling four-dimensional trajectory, prove a strict deficit in (26), a positive lower bound for (30) at one fixed rank factor, or the sign in the periodic version of Section 4 for one generating physical span. This last challenge is open here.

## Primary sources and relation to earlier work

* M. Lüscher, [Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories](https://doi.org/10.1007/BF01614090), *Communications in Mathematical Physics* **54** (1977), 283–292. The transfer construction motivates the distinction between gauge projection and kinetic convolution.
* V. Kazakov and Z. Zheng, [Bootstrap for finite N lattice Yang–Mills theory](https://arxiv.org/abs/2404.16925), especially Sections 2–3. Their hierarchy motivates the loop-equation and positivity inputs. Theorem 1 here uses a larger link-polynomial test space.
* Y. Guo, Z. Li, G. Yang and G. Zhu, [Bootstrapping SU(3) lattice Yang–Mills theory](https://doi.org/10.1007/JHEP12(2025)033). This illustrates the importance of including products of traces at finite rank.
* Y. Meurice, [Roadmap for proving the Yang–Mills gap with the Tensor Renormalization Group](https://arxiv.org/abs/2612.06189), December 2026. This discusses the distinction between controlled representations of a cutoff transfer and control through the scaling limit.
* A. Guerrieri, A. Miscioscia and L. Rastelli, [Hadron masses from the lattice bootstrap](https://arxiv.org/abs/2612.35624), December 2026, discussion on page 7. Excluding proposed gaps yields upper bounds on masses there. The two-sided finite-volume comparison above has a different input and does not itself supply a uniform physical lower bound.

The estimates and comparison construction above are given with derivations. No priority or full-solution claim is made.
