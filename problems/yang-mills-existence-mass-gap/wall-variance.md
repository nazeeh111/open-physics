# From a conditioned physical-time block to a Hamiltonian gap

**Status.** This note isolates a sufficient estimate on the information about a time slice carried by spatial walls. It proves a two-sided calibration in the massive Gaussian lattice field and an explicit finite-cutoff lower bound for the Wilson measure. A bound that survives the four-dimensional Yang–Mills continuum limit remains open.

## A variance criterion at fixed physical time

Let $X,Y$ be configurations on slices a physical time $\tau>0$ apart. Suppose their stationary law realizes the vacuum-transformed reversible transfer operator $P_\tau$ through $\langle F,P_\tau G\rangle=\mathbb E[\overline{F(X)}G(Y)]$. Choose a tiling independently and let $Z$ record its position and the histories of its separating walls. Assume the following for a finite volume.

1. Given $Z$, the pairs of interior endpoint configurations from distinct cells are independent, and each cell's maximal correlation across the two endpoints is at most $q<1$. Maximal correlation here takes the supremum over square-integrable centered functions under the conditional endpoint marginals. This cell assumption must cover restrictions of the allowed global functions. Global gauge invariants can have open indices on a cell boundary.
2. At either endpoint, every physical slice observable $F$ obeys $\mathbb E\operatorname{Var}(F\mid Z)\ge\delta\operatorname{Var}(F)$ with the same $\delta>0$. The expectation includes the tiling.

Then the norm of $P_\tau$ on centered physical functions is at most $1-\delta(1-q)$. Indeed, at fixed $Z$ each cell conditional-expectation operator acts on constants by the identity and has centered norm at most $q$. In the tensor product the nonconstant summands contain at least one such centered factor. This proves the same contraction for all cells together. For centered, unit-variance $F(X),G(Y)$ set $u=\mathbb E\operatorname{Var}(F\mid Z)$ and $v=\mathbb E\operatorname{Var}(G\mid Z)$. Total covariance, conditional contraction and Cauchy–Schwarz give

$$
|\mathbb E[\overline F G]|\le q\sqrt{uv}+\sqrt{(1-u)(1-v)}
\le 1-\tfrac{1-q}{2}(u+v)\le1-\delta(1-q).
$$

For $P_\tau=e^{-\tau H}$ this gives a lower bound $-\tau^{-1}\log(1-\delta(1-q))$ on the vacuum-complement spectrum when the norm bound is positive. A zero bound on the norm forces the centered space to vanish for a strongly continuous Hamiltonian semigroup. Application to a continuum limit requires convergent endpoint forms on a dense physical subspace, uniform $q,\delta$ at the same physical $\tau$, and a nonzero finite-energy excitation. This argument uses the classical tensorization of maximal correlation. [Beigi and Gohari](https://arxiv.org/abs/1611.01335)

### A single physical-scale estimate

Allow the conditional cell bound q(Z) to depend on the wall histories. The conditional covariance of centered, unit-variance F and G is bounded in absolute expectation by E[q(Z)(Var(F|Z)+Var(G|Z))/2]. The covariance of the conditional means is bounded by 1−E[(Var(F|Z)+Var(G|Z))/2]. Consequently a uniform lower bound θ on the ratio

    E[(1−q(Z)) |F(X)−F(X′)|²] / (2 Var(F(X)))

at both endpoints implies a physical-time transfer contraction of 1−θ. The two endpoint samples X and X′ here are independent replicas conditional on the same walls. This ratio is a Rayleigh quotient for the reversible update that samples the walls given the present slice, refreshes the slice conditional on the walls with probability 1−q(Z), and otherwise keeps it. The estimate is required for every nonconstant physical observable, including those that concentrate their variance on exceptional wall configurations.

## Exact Gaussian calibration of the wall variance

Take a periodic $d$-dimensional spatial lattice of side $L\ge3$ in sites and spacing $a$. Euclidean time is continuous and runs over the real line. The real Gaussian field has covariance kernel in time

$$
C(t)=\tfrac12 K^{-1/2}e^{-|t|\sqrt K},\qquad K=\mu^2-\Delta_a,\quad \mu>0,
$$

using counting measure for the spatial inner product. This is the inverse of the local precision $-\partial_t^2+K$. Choose an integer $\ell\ge2$ dividing $L$, and translate uniformly the union of coordinate hyperplanes at multiples of $\ell$ lattice steps. Let $Z$ contain their full time histories and translation. The side between consecutive wall planes is $R=\ell a$. The interiors are disjoint cubes with $\ell-1$ sites per axis.

Conditioning on walls leaves the Dirichlet restriction $-\partial_t^2+K_D$ as each cell's interior precision. This follows by restricting the quadratic form to zero-wall fluctuations. Equivalently, conditional Gaussian covariance is the inverse of the interior principal precision, which follows by Schur complementation on a finite time mesh and then Fourier transformation in continuous time. Different cells have independent fluctuations. The mean depends on wall values and the covariance is deterministic for each translation. With
$$
\lambda_D=4d a^{-2}\sin^2(\pi/(2\ell)),
$$
the conditional cell maximal correlation at lag $\tau$ is exactly $e^{-\tau\sqrt{\mu^2+\lambda_D}}$. The independent Dirichlet modes have respective normalized two-time correlations $e^{-\tau\sqrt{\mu^2+\lambda_j}}$. Hermite products diagonalize the Gaussian channel, and its largest centered singular value is realized by the first mode. In particular $\lambda_D\ge4d/R^2$ gives a contraction bounded away from one as $\mu\downarrow0$ at fixed $R,\tau$.

Define $\delta_*$ as the infimum of the averaged wall residual variance divided by total variance over all nonconstant square-integrable endpoint functions. Then
$$
2^{-d}\,\frac{\mu}{\sqrt{\mu^2+\lambda_D}}
\ \le\ \delta_*\ \le\ \left(1-\ell^{-1}\right)^d\frac{\mu}{\sqrt{\mu^2+\lambda_D}}.
$$
In particular $\lambda_D\le d\pi^2/R^2$ gives a lower bound uniform in commensurate cutoffs. The upper and lower bounds agree in order for both small and large $\mu R$, with constants depending only on dimension.

**Upper bound.** For the sum of all $N=L^d$ fields, the unconditioned variance is $N/(2\mu)$ by the constant spatial mode. Only $N(1-1/\ell)^d$ interior sites fluctuate given the walls. Every interior covariance has norm at most $1/(2\sqrt{\mu^2+\lambda_D})$. Taking the ratio proves the bound. The unconditioned maximal time correlation equals $e^{-\mu\tau}$, which tends to one in the same limit in which the conditioned cell bound stays strictly smaller than one.

**Lower bound on linear functions.** Averaging the conditional endpoint covariance over translations makes it spatially translation invariant, so its Rayleigh quotient relative to $C(0)$ is diagonal in Fourier modes. Fix a mode $f(x)=e^{ik\cdot x}$ and put $\kappa(k)^2=4a^{-2}\sum_j\sin^2(k_j a/2)$ with $x$ in physical coordinates. In each cell index sites by $y_j=1,\ldots,\ell-1$ and taper $f$ by the positive Dirichlet ground state $s(y)=\prod_j\sin(\pi y_j/\ell)$, yielding $v=sf$. Twice applying Cauchy–Schwarz gives
$$
\langle f,K_D^{-1/2}f\rangle\ \ge\ \frac{|\langle f,v\rangle|^2}{\langle v,K_D^{1/2}v\rangle}
\ \ge\ \frac{|\langle f,v\rangle|^2}{\|v\|^2\sqrt{\langle v,K_Dv\rangle/\|v\|^2}}.
$$
The nearest-neighbor overlap of $s$ in each direction, with its zero extension at the wall, is $\cos(\pi/\ell)\|s\|^2$. Inserting the phase $f$ therefore gives the exact energy quotient
$$
\langle v,K_Dv\rangle/\|v\|^2
=\mu^2+\lambda_D+\cos(\pi/\ell)\kappa(k)^2.
$$
In one coordinate the sine sum is $\cot(\pi/(2\ell))$ and the squared sine sum is $\ell/2$. Summing the cell bounds, including the factor $1/2$ in the covariance, and dividing by the unconditioned variance $N/(2\sqrt{\mu^2+\kappa(k)^2})$, gives
$$
\left(\frac{2\cot^2(\pi/(2\ell))}{\ell^2}\right)^d
\frac{\sqrt{\mu^2+\kappa(k)^2}}
     {\sqrt{\mu^2+\lambda_D+\cos(\pi/\ell)\kappa(k)^2}}.
$$
The prefactor is at least $2^{-d}$, since $\tan t/t$ is increasing up to $\pi/4$ and hence $\tan(\pi/(2\ell))\le 2/\ell$. The remaining factor is at least $\mu/\sqrt{\mu^2+\lambda_D}$ by squaring. This proves the claimed lower bound on linear observables. Complex modes provide a basis for the complexification of the real linear space.

**Passage to every centered observable.** Identify the first Gaussian chaos of the endpoint with a Hilbert subspace $E$ of the full field's linear Gaussian space. For a fixed translation $s$, let $Q_s$ be orthogonal projection onto the closed span of its wall data and $T_s=P_E Q_s|_E$. Then $0\le T_s\le I$. On the $n$th endpoint chaos the squared norm of projection onto functions of the walls is the quadratic form of $T_s^{\otimes n}$ on symmetric tensors. One way to see this is to condition the Wick exponential $\exp(X-\|X\|^2/2)$ of a linear Gaussian variable $X$. Gaussian orthogonality gives the Wick exponential of $Q_sX$, and comparison of coefficients gives the tensor formula. For $n\ge1$,
$$
T_s^{\otimes n}\le T_s\otimes I^{\otimes(n-1)}.
$$
The linear estimate is $\mathbb E_s T_s\le (1-\delta_{\rm lin})I$, where $\delta_{\rm lin}$ is the optimal residual fraction for linear functions. Averaging the tensor inequality extends the same bound to every nonconstant chaos. Orthogonality and density of Hermite polynomials give $\delta_*=\delta_{\rm lin}$.

At τ=R and 0<μR≤1 the criterion therefore certifies a Gaussian bulk energy threshold at least 2^(−d)(1−exp(−2√d))μ/√(1+dπ²). The spatially constant mode has energy μ. This lower and upper comparison is uniform in the commensurate cutoff and recovers the correct order of the bulk mass.

## What direct conditioning proves in Wilson theory

There is a finite-cutoff residual bound for the actual Wilson measure. Use periodic spatial side $L\ge3$, periodic Euclidean time of at least three slices, compact gauge group and normalized Wilson defect $0\le W\le2$. Suppose all plaquette coefficients are between $0$ and $B$. At spatial walls as above, freeze the full histories of all links with at least one endpoint on a wall. Take $\ell\ge3$ dividing $L$. Remaining links in different cell interiors have no common plaquette. This supplies conditional product structure. A repeated wall translation in Euclidean time is used at the two endpoints.

Let $X$ be the complete collection of spatial links in a fixed time slice. Condition first on all links outside $X$. At most $3L^3$ spatial and $6L^3$ temporal plaquettes involve $X$. The oscillation of their total energy is at most $D=18BL^3$. Thus for every conditioned exterior the density of $X$ relative to product Haar lies in $[e^{-D},e^D]$. The same bounds hold for the marginal of $X$. For fixed translation $s$, next condition on its wall links $X_{W_s}$ in the slice. These two conditioning steps supply at least the information of the wall histories. Averaged conditional variance can only decrease with the added information. Its variational expression inside the conditioned layer is an infimum over predictors $g(X_{W_s})$. The density lower bound gives
$$
\mathbb E\operatorname{Var}_{\rm Wilson}(F(X)\mid Z)
\ge e^{-D}\,\mathbb E_s\mathbb E_{\rm Haar}\operatorname{Var}_{\rm Haar}(F(X)\mid X_{W_s}).
$$
Under product Haar split $F$ into its orthogonal components indexed by subsets of links, by tensoring constants and mean-zero factors. Conditional expectation on the wall links retains precisely the components supported entirely on those links. For each nonempty subset, pick a link in it. A uniform wall translation makes this link interior with probability
$$
p_{\rm in}= (\ell-2)(\ell-1)^2/\ell^3.
$$
The factor $\ell-2$ permits both ends of the link to avoid the wall in its direction. The other factors concern the two transverse coordinates. When the selected link is interior that component contributes to the residual variance. Finally $\operatorname{Var}_{\rm Wilson}F\le e^D\operatorname{Var}_{\rm Haar}F$ by choosing the Haar mean in the variational characterization of variance. Thus
$$
\delta_{\rm Wilson}\ge p_{\rm in}\exp(-36BL^3).
$$

The bound applies to all square-integrable slice functions, including gauge invariants. It loses control as spatial volume or inverse coupling increases. The outstanding estimate is a positive residual fraction for physical observables, uniform in these limits, together with cell contraction at fixed physical $\tau$. Replacing $D$ by a single plaquette's oscillation in this proof would omit the spatial extent of an arbitrary centered observable. The Gaussian calculation exhibits this issue in a local theory with a unique massive phase for each $\mu>0$. In particular, the boundary-conditional gap of a small region can reflect its Dirichlet size even when the bulk develops arbitrarily low energies. The finite three-link computation of Mihajlovic likewise leaves a physical block comparison as a hypothesis. Chatterjee's confinement criterion assumes specified boundary-uniform spatial mixing and treats a different implication. [Mihajlovic](https://arxiv.org/abs/2611.11534), [Chatterjee](https://arxiv.org/abs/2006.16229)

### A finite-cutoff bound on the other block parameter

For open temporal ends, fix all wall histories. In a single cell the transition weight w(x,y) between successive interior spatial slices, after integrating the internal temporal links, lies between exp(−D) and 1 up to single-slice factors, where D=6B(ℓ+1)³. There are at most 3(ℓ+1)³ lower spatial edges of temporal plaquettes in the cell closure and each defect is at most two. The conditional slice process is a time-inhomogeneous Markov chain. Integrating out the future gives each transition as w(x,y)m(dy) normalized at x, with the future measure m independent of x. Each transition and its second marginal ν lie between exp(−D) and exp(D) times the same probability m/m(1). Each transition therefore dominates exp(−2D)ν. Removing this common component leaves, after normalization, a Markov kernel with second marginal ν, an L² contraction by Jensen. Thus the centered norm at j time steps is at most (1−exp(−2D))^j, uniformly in the frozen wall configuration. For B=0 the norm vanishes. The Wilson residual proof above also applies with open time ends. Both inputs of the criterion are consequently explicit for finite boxes; the estimates degenerate on refinement at fixed physical cell size.
