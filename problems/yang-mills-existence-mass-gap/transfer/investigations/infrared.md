# What a sparse expansion can see in four-dimensional gauge theory

Research note, 29 December 2026 UTC. All lengths in the lattice arguments are in lattice steps until a spacing is specified. The propositions below are mathematical arguments on paper. They do not have a Lean verification in this note.

**Result.** A positive expansion about independent gauge fields in the 12 and 34 planes gives an exponential bound for every square-integrable local observable. The criterion tolerates interactions of unbounded range at a cost exponential in their diameter. A variant tolerates rare large interactions. The exponent is independent of both within-plane Wilson couplings in a free box. A separate quantitative bound deals with boundary data. These are genuine estimates for a restricted set of actions.

**Limitation.** Theorem 3 proves that the tuned isotropic Wilson measure forces protected paths across large squares in any positive representation of type (7). This holds even for groups with trivial center and mark-dependent paired couplings. Corollary 4 extends the obstruction to the weak levels of the specified blocked histories, under the explicit source inputs in §6. More general changes of variables could evade it. An explicit four-dimensional massless example shows that an invertible local observation can already have a product law. Locality of the inverse on the observables of interest is a substantive issue.

## 1. What can be reused

### A bound in the actual construction

Read the October submission at [3456e5e](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) at the level of the detailed construction. For a fixed compactly smeared finite complex sum of words $w$, with vector $v_{i,w}$ in phase $i$, it includes
```math
 \left\|\mathbf 1_{(0,u]}(H_i)v_{i,w}\right\|^2\le M_w u^2,\quad 0<u\le1,
 \qquad
 0\le \langle v_{i,w},(e^{-sH_i}-Q_i)v_{i,w}\rangle
       \le M'_w s^{-2},\quad s\ge1.
```
Here $Q_i$ is the entire zero-energy projection. Both constants can be chosen uniformly in the compact phase space of the specified extraction. The reference length fixes the numerical unit in the restrictions on $u$ and $s$. The constants may depend on the word and extraction.

* [EveryPhase/Light, lines 34–132 and 197–227](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/EveryPhase/Light.lean#L34-L227) uses the finite spatial support of a time-averaged commutator. Its odd time multiplier bounds the energy on the shell $(u/2,u]$ from below by a multiple of $u$. Spatial Fourier localization costs $O(u^3)$ by the forward cone. Summing shells gives the first estimate.
* [EveryPhase/Decay, lines 22–76 and 173 onward](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/EveryPhase/Decay.lean#L22-L191) uses tail integration. After increasing $M_w$ using the total mass, integrate the first bound against $s e^{-su}\,du$ over the positive half-line to get $2M_w/s^2$.
* [EveryPhase/Vacuum, lines 48–159](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/EveryPhase/Vacuum.lean#L48-L159) uses almost-everywhere vacuum uniqueness, continuous pairings and full support of the phase measure to extend a vacuum-subtracted estimate. Taking $s$ to infinity and using density then identifies $Q_i$ with the vacuum line in every phase.

For comparison, the positive measure $E e^{-E}\,dE$ in fixed energy units has weight at most $u^2/2$ below $u$ and heat transform $(1+s)^{-2}$. The estimate is compatible with a continuum starting at zero. Using the same constant for all unit vectors would change the problem. Any nonzero spectral projection has norm one.

The [November existence statement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/Existence.lean#L18-L48) and [perturbative matching source](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean#L44-L60) must be used with their own witnesses. A fixed-order estimate as distance tends to zero gives no large-time exponential bound by itself.

### Subsequent checks and approaches

* [Ohta, arXiv:2612.40437v1, Proposition III.1 and Theorems IV.3 and V.2, pp. 5–12](https://arxiv.org/pdf/2612.40437v1#page=5) separates finite positive-energy content from a lower threshold. The public boundary clause alone admits a failed uniqueness argument because a nonintegrable Bochner integrand can evaluate to zero by convention. The counterexample concerns boundary uniqueness. The actual October hierarchy has multilinear field slots. Ohta reports checking the strengthened finite-mass theorem against the October tree in the group archive at 319ecd52. [Source deposit](https://doi.org/10.5281/zenodo.25511230). I did not rebuild this dependency.
* [Shabir, Gunara and Faizal, arXiv:2612.30552v1, Hypothesis 4.2, (4.15)–(4.21), Theorem 4.3 and §8](https://arxiv.org/pdf/2612.30552v1#page=20) require positive matching and backward comparison bounds. In particular their (4.21) controls each nonzero eliminated subspace at each blocking step. A pullback that intertwines time on its range leaves that hypothesis open.
* In the earlier [arXiv:2606.19362v1, Appendix E, Lemma E.5 and Theorem E.7, pp. 207–210](https://arxiv.org/pdf/2606.19362v1#page=209), the equivalence to contraction on the complement of a selected vacuum needs a simple zero eigenspace. The operator $\operatorname{diag}(0,0,1)$ violates that equivalence as stated. Even with simplicity, the assertion (E.46) for each centered local observable needs nonzero spectral weight arbitrarily close to the common threshold. A product of free scalar theories of masses 1 and 2, with the second field alone smeared by a test nonvanishing at its rest momentum, has full threshold 1 and observed rate 2. These are checks of the stated inferences. The later conditional transport argument above makes more explicit which dynamical estimates are missing.
* [Shen, arXiv:2611.39042v1, Theorems 1.2 and 6.1, §§2–6](https://arxiv.org/pdf/2611.39042v1#page=2) gives exponential plaquette-trace correlations in free rectangles and Gibbs uniqueness. In dimension four the group is $SU(N)$, the exponent is $(\log 2)/2$ for vertex $\ell^1$ distance, and $\beta_{12},\beta_{34}$ can be arbitrary finite nonnegative numbers. The four mixed orientations must each obey $N^2\beta_{ij}\le b_*(4)$ in that paper's convention. This is the starting point for §2 below. Its coupling convention is $N\beta_{ij}\operatorname{ReTr}U_p$. With the normalized trace it is $N^2\beta_{ij}$.
* The success of two-dimensional spin arguments is suggestive but their boundary assumptions matter. For example [Ding, Huang and Yang, arXiv:2611.04908v2, Theorem 1.1 and Remarks 1.2–1.3](https://arxiv.org/pdf/2611.04908v2#page=2) cover the ferromagnetic two-dimensional $O(N)$ model, free or constant boundary as specified. Holding all other link orientations fixed in four-dimensional $SU(2)$ Wilson theory gives a **three**-dimensional family of spins on $S^3$ per longitudinal step. A plaquette couples a pair through left and right multiplication by fixed group elements. These spatially dependent rotations can have nontrivial holonomy. A flat untwisted two-dimensional estimate cannot be applied directly.

These readings track mathematical input and reported checks. They do not amount to independent replay of the upstream Lean projects. For the target see [Jaffe and Witten, §4, pp. 6–7](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).

## 2. A criterion that allows long and rare interactions

Let $\Lambda\subset\mathbb Z^4$ be a free rectangular box. On its oriented links put a compact matrix group $G$ with product Haar probability. Use the inverse on a reversed edge. The base measure has density proportional to
```math
 \prod_{p\parallel 12,34} W_p(U_p)
```
where $U_p$ is the plaquette holonomy and the $W_p$ are positive bounded measurable class functions. Every edge belongs to one planar layer of one of the two types. Modify this density by $\exp(\sum_j V_j)$ for a finite family of real bounded interactions. Each $V_j$ depends only on links with endpoints in a specified vertex set $A_j$. Put
```math
 w_j=\max(1,\operatorname{diam}_\infty A_j),\quad
 q_j=1-e^{-2(\sup V_j-\inf V_j)},\quad
 D_\eta=\sum_{z\in\mathbb Z^4}e^{-\eta\|z\|_\infty}.
```
The sets can be disconnected. For fixed $\eta>0$ suppose
```math
 b=\sup_x\sum_{j:x\in A_j}|A_j| q_j e^{3\eta w_j} < b_*=(1+D_\eta)^{-1}.                       \tag{1}
```
There is no smallness condition on the $W_p$.

**Proposition 1.** For complex $L^2$ functions $F,G_1$ supported on link sets with respective nonempty vertex supports $A,B$,
```math
 |\operatorname{Cov}(F,G_1)|
 \le C_\eta |A||B| \exp\{3\eta(w_A+w_B)-\eta d_\infty(A,B)\}
        \sqrt{\operatorname{Var}F\,\operatorname{Var}G_1}.                                  \tag{2}
```
Here covariance conjugates the first argument, $w_A,w_B$ are defined as for $w_j$, and $C_\eta$ also depends on the slack $b_*-b$. For a fixed support size this controls normalized indicators of arbitrarily rare events. A countable family of interactions in a finite box obeying (1) is allowed by limiting from finite families after subtracting the infima. Indeed (1) bounds the sum of the oscillations there, by comparability of $q_j$ and the oscillation when $q_j\le b<1$. The normalized densities converge uniformly relative to the base law.

**Proof.** Draw independent copies $U^1,U^2$. Mark each interaction conditionally independently with probability
```math
 1-\exp\{2\inf V_j-V_j(U^1)-V_j(U^2)\}\le q_j .
```
Given the marks, the joint density on two copies has the paired factors in each copy and, for each marked index, the nonnegative factor
```math
 H_j=e^{V_j(U^1)+V_j(U^2)-2\inf V_j}-1 .
```
Crucially this factor is invariant under exchanging both fields on its support. This expansion is Shen's replica argument with a general bounded interaction.

Include $A$ and $B$ as deterministic marked sets. Form primary components by joining marked sets sharing a vertex. Enclose each component in its smallest axis-aligned box. Then join intersecting boxes. Write $\mathcal C$ for the event that $A$ and $B$ are connected in this last graph.

Protect the links read by the marked factors and the two tests. In any paired plane, dual faces adjacent across an unprotected edge remain joined. The dual graph includes the exterior. Integrate all faces reachable from the exterior by rooting a spanning tree there and processing faces in order of increasing depth. At a face the primal edge to the parent occurs in only that face's remaining weight, and its Haar integral is constant. A surviving face is enclosed by a simple circuit of protected edges. To see this, the boundary of its finite dual component consists of protected edges and is even at every vertex. Decompose this boundary into simple circuits. A ray from the interior of the face in general position crosses an odd number of boundary edges. At least one circuit encloses the face. Its consecutive edges lie in supports sharing vertices. The enclosing primary box therefore contains the entire face.

On $\mathcal C^c$ exchange the two copies on the joined boxes of $A$. Every surviving interaction is invariant. The product
```math
 Y=\overline{(F(U^1)-F(U^2))}(G_1(U^1)-G_1(U^2))
```
changes sign. Hence $2\operatorname{Cov}(F,G_1)=\mathbb E[Y\mathbf 1_{\mathcal C}]$. All exchanges and integrations hold first for bounded tests and then by truncation.

We now bound $\Pr(\mathcal C\mid U^1,U^2)$ uniformly, without paying for every member or every interior site of a large component. In each box of a simple connecting chain, take a shortest path of primary members between vertices attaining the box diameter in the maximum norm. A single set is allowed. The sum $W_i$ of the widths on this path dominates the diameter of box $i$. The selected paths use distinct marked indices. Choose an anchor $x_i$ in the first member of each path. For any fixed $x_0\in A$ we have
```math
  \|x_1-x_0\|_\infty\le W_1,\quad
  \|x_{i+1}-x_i\|_\infty\le W_i+W_{i+1},\quad
  d_\infty(A,B)\le\sum_i W_i.                                                     \tag{3}
```
The last inequality follows by walking between intersection points of successive boxes.

To count paths, give each deterministic set $S=A,B$ a dummy weight
```math
 q_S=\frac{b_*-b}{4 |S|e^{3\eta w_S}} .
```
The enlarged sum in (1) is at most $b'=(b_*+b)/2$. Any disjoint family of paths selected above has conditional probability of all its required marks at most the product of their weights divided by $q_Aq_B$, whether the deterministic sets occur on the selected paths or not. After this bound, allow repetitions in the **sum** of weights. For each fixed anchor $x$, paths of $k$ members with first set containing $x$ have total weight at most $(b')^k$ when each weight is multiplied by $e^{3\eta w_j}$. At each step sum over the next vertex of contact using at most $|A_j|$ choices. This proves the assertion by induction. The sum over $k\ge1$ is at most $b'/(1-b')$.

Use (3) to charge one factor $e^{\eta W_i}$ per path for the total distance and at most two for the successive anchor bounds. Specifically each successive anchor contributes a kernel $e^{-\eta\|x_i-x_{i-1}\|_\infty}$ and the price $e^{\eta(W_i+W_{i-1})}$ with $W_0=0$. The anchor sums cost $D_\eta$ each. For chains of $k$ boxes the resulting bound is
```math
 (q_Aq_B)^{-1} e^{-\eta d_\infty(A,B)}
       \left(\frac{D_\eta b'}{1-b'}\right)^k .
```
The geometric series converges. Condition on the two fields before bounding the absolute expectation of $Y$. Cauchy–Schwarz gives $\mathbb E|Y|\le 2\sqrt{\operatorname{Var}F\,\operatorname{Var}G_1}$ and proves (2). $\square$

**Variant for large localized interactions.** It suffices for the unconditional probability bound that every finite list of distinct marks obey
```math
 \Pr(S\subseteq R)\le \prod_{j\in S} q_j .
```
Here $R$ is the active set, and the mark law need only have conditional densities with the factor supports and exchange symmetry used above. With this averaged bound, apply Cauchy–Schwarz to $Y\mathbf1_{\mathcal C}$, then Hölder to $Y$. The distance rate becomes $\eta/2$, the geometric prefactor is square-rooted, and the norm factor can be replaced by $2\|F-\mathbb EF\|_4\|G_1-\mathbb EG_1\|_4$. One-point rarity alone does not give a product bound. Simultaneously activating every interaction with probability $\epsilon$ has small marginals and fails it for every long list.

For bare mixed plaquettes $V_j=\gamma_j\operatorname{ReTr}(\rho(U_j))/\dim\rho$, one may take $q_j=1-e^{-4\gamma_j}$ at $\gamma_j\ge0$. There are at most 16 mixed plaquettes touching a vertex, each with 4 vertices and width 1. Thus (1) follows from
```math
 64 e^{3\eta}(1-e^{-4\max_j\gamma_j}) < (1+D_\eta)^{-1}.
```
The small threshold is a sufficient bound only. It is independent of the two paired couplings, group dimension and volume. In particular it can be used with a fixed nonzero mixed coupling. The exact sum is $D_\eta=1+\sum_{k\ge1}(64k^3+16k)e^{-\eta k}$ by counting the boundary of the maximum-norm ball.

## 3. A boundary estimate at large paired coupling

Now take $G$ compact connected, of dimension $d>0$, and fix a faithful unitary representation $\rho$, realified if desired. Write
```math
 w(g)=1-\operatorname{ReTr}\rho(g)/\dim\rho,\qquad
 \omega_\beta(g)=e^{-\beta w(g)}\Big/\int e^{-\beta w(h)}\,dh .
```
Take the paired factors to be $\omega_{\beta_p}$ with $0\le\beta_p\le B-1$, $B\ge1$. Constants in this section can depend on $G,\rho$.

**Lemma 2.** For $m\ge2$,
```math
 \|\omega_{\beta_1}*\cdots *\omega_{\beta_m}-1\|_\infty
       \le C B^{d/2}\exp(-c(m-2)/B).                                               \tag{4}
```

**Proof.** Use a bi-invariant Riemannian distance. Faithfulness and Taylor expansion show $w(g)$ is comparable to squared distance from the identity, first nearby, then globally by compactness. For $r=c_0(1+\beta)^{-1/2}$ the density is bounded above by $C r^{-d}$ and below by $c r^{-d}$ on the radius-$r$ ball, by integration in local coordinates. Its self-convolution has the same lower bound on the ball of radius $r/2$, by intersecting two balls. Let $K$ be convolution by $\omega_\beta$, which is self-adjoint by inversion symmetry. For $f\perp1$ put $J(h)=\|R_h f-f\|_2^2$ for right translation. If $|h|\le r/4$, average
```math
 J(h)\le 2J(y)+2J(y^{-1}h)
```
over $|y|\le r/4$ to obtain $J(h)\le C\langle f,(I-K^2)f\rangle$. Every element is a product of at most $C/r$ such increments along a geodesic. Hence $J(g)\le C r^{-2}\langle f,(I-K^2)f\rangle$ for all $g$. The Haar integral of $J$ is $2\|f\|_2^2$. This proves $\|K|_{1^\perp}\|\le e^{-c/(1+\beta)}$. Put the first and last centered densities in $L^2$ at cost $C B^{d/4}$ each and apply this contraction between them. $\square$

**Application to boundary data.** In the integer box $[-2L,2L]^4$, compare a fixed bounded test $F$ near the origin in the presence of any two fixed exterior configurations, or one fixed configuration and free boundaries. Include interactions reaching outside in (1) with their original widths and oscillations. For fixed support of $F$ and large $L$, the difference of expectations is bounded by
```math
 C_F \|F\|_\infty
   \left[e^{-\eta L}+ L^4 B^{d/2}e^{-c L/B}\right].                              \tag{5}
```
Here $C_F$ depends on the support and the constants of (1) and (4), with no dependence on the values of $F$. The bound can always be capped at $2\|F\|_\infty$.

To prove this, draw one copy from each law. In expanding a factor across the boundary, subtract the two infima separately. The same $q_j$ works, counting an absent interaction as zero. Use only the test support as a deterministic mark. A chain from its joined boxes to the complement of $[-L,L]^4$ has probability at most $C_F e^{-\eta L}$ by (3), since it needs total width at least $L-O_F(1)$. Any nonsymmetric marked factor touching the source component would force such a chain.

Protect active edges and test edges. In each paired plane meeting the inner box, use the bounded dual graph of the interior faces with unprotected bonds between them, without joining faces through the exterior. A dual component that reaches both the inner box and the plane perimeter contains $m\ge L-O(1)$ faces. Integrate its faces on a dual spanning tree **from leaves to root**, retaining the root factor. The primal variables integrated are interior edges, unprotected and absent from all perimeter terms. Merging a child into its parent convolves their two weights. Indeed their oriented boundaries use the common link oppositely. Rotate each word cyclically by centrality and integrate the link by Haar invariance. This replaces $f(A g)h(g^{-1}D)$ by $(f*h)(AD)$ with an appropriate choice of the remaining words. Untouched edges may occur several times in the result, which causes no problem. Work in each copy separately. By (4) each resulting root weight differs from 1 uniformly by at most $CB^{d/2}e^{-cL/B}$. Remove these root factors at a total cost of at most $CL^4B^{d/2}e^{-cL/B}$ in total variation. For a sum of errors below $1/4$ this follows by bounding the product and its normalizing constant, and for a larger sum use total variation at most one.

Every remaining interior dual component meeting the inner box is enclosed by a protected circuit as in §2. Face factors away from the inner box cannot touch the source component when the chain event fails. Crossing paired plaquettes read only boundary links inside the box. Exchange at the source then kills the conditional expectation of $F(U^1)-F(U^2)$ in the modified measure, proving (5). This controls boundary correlations even when $B$ grows logarithmically in $L$. For fixed finite couplings and finite-range interactions satisfying (1) it also proves uniqueness among Gibbs measures with those conditional distributions, by conditioning on the exterior and then sending $L$ to infinity. Periodic measures with the same local specifications have the same limiting local expectations by conditioning on an interior box.

## 4. From the restricted dynamics to a spectral inequality

For the anisotropic Wilson plaquette action with all couplings strictly positive, constant by orientation and satisfying (1) in the four mixed directions, choose direction 4 as Euclidean time. Fix finite free spatial sides, then send the temporal endpoints to infinity. The unnormalized one-step transfer on the spatial link variables has the form
```math
 T_0=M\Pi K M,
```
up to an irrelevant positive constant. Here $M$ multiplies by the square root of the spatial plaquette weight, $\Pi$ averages over vertex gauges and $K$ is a tensor product of one-link convolutions by the temporal Wilson densities. The formula follows by integrating the temporal links on a single cut. $M$ and $K$ commute with the gauge projection. The convolution is positive as an operator by expanding the exponential of the real matrix inner product. Its quadratic form is strictly positive on nonzero vectors because all tensor powers enter with positive coefficients and matrix polynomials in the faithful realified representation are dense in continuous functions on the compact group, by Stone–Weierstrass. This argument also holds on the finite product.

The kernel of $T_0$ is continuous, symmetric and strictly positive pointwise. Compactness and taking absolute values in the leading Rayleigh quotient give a strictly positive normalized top eigenfunction $\psi$ and simplicity of the top eigenvalue. Indeed the eigenfunction equation enforces strict positivity once a nonnegative maximizer is chosen, and any second real independent top vector could be chosen orthogonal to $\psi$, hence would change sign. Its absolute value would strictly improve that quotient. Normalize $T=T_0/\|T_0\|$ and restrict to gauge invariants. Powers of $T$ converge to the ground projection, giving the stationary covariance
```math
 \operatorname{Cov}(F_0,F_k)=
     \langle (F-\mathbb EF)\psi,T^k (F-\mathbb EF)\psi\rangle .
```
Every vector perpendicular to $\psi$ on this finite spatial box has the indicated form with $F\in L^2(\psi^2\,dU)$, by division by $\psi$. Bound (2) passes to stationary bounded tests, then by truncation to square-integrable ones. At each fixed spatial box the prefactor is finite, independent of $k$. Positivity of the spectral measure therefore forces
```math
 \sigma(T)\subset[0,e^{-\eta}]\cup\{1\}.                                           \tag{6}
```
If a vector had nonzero weight in $[e^{-\eta}+\epsilon,1)$, its contribution would eventually exceed its allowed rate. The estimate is uniform over spatial volumes. The time limit here was taken first. It is legitimate for this particular restricted model. It does not change the order of limits of any upstream continuum construction.

For any vacuum reconstruction from local limits of these stationary laws with a positive time shift and dense finite words, the same spectral argument works on word vectors. An alternative is to pass the bound $\|T^k-P_\psi\|\le e^{-k\eta}$ directly in the reflected word pairings before taking the closure. For spacing $a_t$, positive integers $\ell,k$, $s=\ell a_t$, $h=k a_t$, and $r=e^{-k\eta}$, the requested raw matrix inequality follows because $x^\ell(1-x^k)(r-x^k)$ is nonnegative on (6). The physical threshold of finite-energy excitations is at least $\eta/a_t$. A zero eigenvalue, if present in a limiting discrete time shift, needs a separate treatment before taking a logarithm. No continuous-time reconstruction at vanishing mesh is asserted here. Keeping the same dimensionless $\eta$ as $a_t\downarrow0$ would push every excitation beyond any fixed physical energy and cannot furnish the required nontrivial limit.

## 5. An obstruction at every large scale on the weak isotropic lattice

The following result uses the actual isotropic action. It is stronger than observing that the smallness constant in (1) fails at weak coupling. A large protected network is unavoidable for **every** positive mixture of the kind specified below, even if the paired couplings are chosen after seeing the marks. This argument needs neither center charge nor independent marks.

Take a nontrivial compact connected matrix Lie group of dimension $d\ge2$, including every compact connected group with simple nonabelian Lie algebra, and a faithful unitary representation as in §3. On a periodic rectangular four-dimensional lattice of periods at least four, use the isotropic Wilson density proportional to $\exp[-\beta\sum_p w(U_p)]$. Suppose it is the marginal of a joint law with an auxiliary variable $M$. Given almost every $M$, suppose the link density has the form
```math
 \frac{1}{Z_M} H_M(U|_{E_M})
       \prod_{p\parallel12,34}\exp[-b_p(M) w(U_p)],
       \qquad 0\le b_p(M)<\infty .                                                    \tag{7}
```
The function $H_M$ can be any nonnegative measurable function of the specified links, with a finite positive normalization. Call the links in $E_M$ protected. The variable $M$ may include other replicas. For example, after conditioning on the marks and the other replica, a positive expansion as in §2 has precisely this form with paired Wilson weights. The set $E_M$ may contain extra links. The coefficients in (7) need no common upper bound.

**Theorem 3.** For every $a>0$ there are $\beta_0,\ell_0$ depending only on $a,G,\rho$ such that, for $\beta\ge\beta_0$, in any 12 or 34 layer and for every fixed simple dual path of $\ell\ge\ell_0$ edges,
```math
 \Pr\{\text{all primal edges crossed by the path are unprotected}\}
       \le e^{-a\ell}.                                                              \tag{8}
```
In particular, for each prescribed rate $c>0$, at sufficiently large $\beta$ a square of side $n$ in such a layer has a left-to-right protected crossing with probability at least $1-C e^{-cn}$ whenever $n$ is sufficiently large and the square fits inside a plane chart of the torus. The same holds in the perpendicular direction. This includes squares with fixed nonzero physical side and $n$ diverging like the inverse mesh. An obstruction to one proof mechanism carries no implication of physical gaplessness.

### Two estimates for the unconditioned Wilson ensemble

The first is a special case of the Gaussian comparison in [Abdul-Hadi, *Plaquette domination and low transfer levels in lattice gauge theory*, ambient Gaussian bound and transfer proof](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/plane-covers.tex#L396-L483). We give the needed proof. For any $k$ distinct plaquettes in a single orientation,
```math
 \Pr\{\operatorname{dist}(U_p,1)>L/\sqrt\beta \text{ for all these }p\}
       \le (C e^{-c_1 L^2})^k .                                                    \tag{9}
```
Realify the representation and give the real matrix space of dimension $m$ the normalized Frobenius inner product. The one-link convolution has kernel
$e^{-\beta|X-Y|^2/2}$ with respect to Haar on the group inside that space. Lowering $\beta$ to $\beta/2$ increases the Fourier spectral density of this ambient Gaussian kernel by a factor at most $2^{m/2}$. This is an order bound for the positive operators, by integrating squared Fourier transforms of finite signed or complex measures, and it survives restriction to the group. Choose one axis of the given orientation as time. Halve the coupling of just these $k$ plaquettes. On a slice with $k_j$ changes, tensoring the order bound, projecting onto gauge invariants and multiplying on either side by the unchanged spatial weight's square root gives $0\le T_j\le 2^{mk_j/2}T$ for the unnormalized transfers. Writing $N$ for the time period, eigenvalue monotonicity and Schatten Hölder yield
```math
 \big|\operatorname{Tr}\prod_{j=1}^N T_j\big|
   \le\prod_j\|T_j\|_N
   \le 2^{mk/2}\operatorname{Tr} T^N .
```
The trace formula is the integral over temporal links as in §4. All the kernels are continuous on a compact space and Hilbert–Schmidt. Dividing by the ordinary partition function bounds $\mathbb E\exp((\beta/2)\sum_{p} w(U_p))$ on the selected set. The global lower bound $w(g)\ge c\,\operatorname{dist}(g,1)^2$ proves (9).

The second estimate concerns the two paired faces $p,q$ incident on an edge $e$ in its own layer. Fix all other links. The two functions of $g=U_e$ are $F_p(g)=w(gx^{-1})$ and $F_q(g)=w(gy^{-1})$ for some $x,y$, by cyclicity and inversion symmetry. For $0<\delta<1<L$, let $S_e$ be the event that **both** holonomies lie within $L/\sqrt\beta$ of the identity and
```math
 \min_{0\le u\le1}\|\nabla_g [u F_p+(1-u)F_q]\|\le\delta/\sqrt\beta.                 \tag{10}
```
The gradient uses the bi-invariant metric. For sufficiently large $\beta$ depending on $L$,
```math
 \Pr(S_e\mid U_{e'}\text{ for }e'\ne e)\le C(1+L)\delta^{d-1}.                     \tag{11}
```
Indeed the true one-link density is bounded by $C\beta^{d/2}$. At a maximum of the density the gradient vanishes and the log density has Hessian bounded in norm by $C\beta$, so integration on a ball of radius $\beta^{-1/2}$ gives this bound. On the two near-identity balls both gradients have norm at most $CL/\sqrt\beta$ and both Hessians are uniformly positive definite. The latter follows from faithfulness at the identity and smoothness. The balls are geodesically convex at these radii. Use a grid of at most $C(1+L)/\delta$ points for $u$ to replace (10) by the same test at one grid point with $2\delta$ in place of $\delta$. At fixed $u$ any two such points $g$ are at distance at most $C\delta/\sqrt\beta$ by integrating the strictly positive second derivative on the joining geodesic. The volume bound and the conditional density bound prove (11). The estimate multiplies over edges sharing no plaquette, by conditioning on their complement. The condition $d\ge2$ makes the right side small with $\delta$.

### Proof of Theorem 3

Fix the dual path and denote successive crossed links by $e_1,\ldots,e_\ell$. Write $p_j$ for the face visited between crossing $e_j$ and $e_{j+1}$, $1\le j<\ell$. The faces are distinct. The proof also permits the first and last crossing to be boundary edges of a rectangle, with only the internal dual faces specified and distinct. Assume all the crossed links are unprotected. Condition on $M$ and all links other than $e_2,\ldots,e_{\ell-1}$. Their joint conditional density, after Haar-preserving changes of individual variables, is
```math
 Z^{-1}\exp\bigg[-\sum_{j=1}^{\ell-1} b_j w(x_j^{-1}x_{j+1})\bigg],
       \qquad x_1,x_\ell\text{ fixed},\quad b_j=b_{p_j}(M).                       \tag{12}
```
Each internal edge occurs in precisely its two neighboring faces, and the other sides of each face are fixed. To obtain these coordinates, choose $x_1$ to represent the first link. Given $x_j$, cyclically rotate the word of $p_j$ and invert if necessary to write its weight as $w(x_j^{-1} A U_{e_{j+1}}^{\pm1} B)$ with fixed $A,B$. Define $x_{j+1}=A U_{e_{j+1}}^{\pm1}B$. This recursion uses only the fixed side transporters in the changes of variables. It does not condition on the value of the interior path links. A simple dual path ensures no further internal path variable occurs as a side transporter. The fixed first and last crossed edges may always be absorbed into the endpoint data.

For an interior index $i$, call it exceptional if either of its two paired faces or its positive direction-3 mixed face has distance above $L/\sqrt\beta$ from the identity, or if $S_{e_i}$ occurs. Here the layer is 12. In layer 34 use direction 1 for the mixed face. These exceptional events are defined using the original link variables alone, independently of $M$. We shall choose $L$ large, then $\delta$ small and a number $K$ large depending on $\delta$.

**Many stiff bonds.** If at least $\ell/8$ of the $b_j$ exceed $K\beta$, then for $\ell\ge48$ at least $\ell/10$ distinct interior links are adjacent to such a bond. This follows by assigning face $j$ to edge $j+1$ and ignoring the last face. Given all other links, its density in (12), or equivalently in the original coordinate, is proportional to $e^{-bF}$, where $b=b_{i-1}+b_i\ge K\beta$ and $F$ is one convex combination in (10). Haar integration by parts on the compact group gives
```math
 b\,\mathbb E\|\nabla F\|^2=\mathbb E\Delta F\le C,
```
with $\Delta=\operatorname{div}\nabla$. Choosing $K\ge4C/\delta^2$ gives conditional probability at least $3/4$ of the gradient bound in (10) for this combination. Either both faces are small and $S_{e_i}$ holds, or one face is already exceptional. The expected number of exceptional indices is at least $3\ell/40$.

**Few stiff bonds.** For each central index $\ell/3\le i\le 2\ell/3$, there are at least $\ell/6$ bonds with $b_j\le K\beta$ on each side. Choose numbers $f_1=f_\ell=0$, $f_i=1$, rising by equal increments only on those low bonds on the left and falling by equal decrements only on the low bonds on the right. Thus
```math
 \sum_j b_j(f_{j+1}-f_j)^2\le 12K\beta/\ell.
```
For a unit Lie algebra vector $X$ translate $x_j$ to $x_j\exp(t f_jX)$ and call this transformation $R_t$. It preserves product Haar. The bond argument in (12) changes up to conjugacy by inserting $\exp(t(f_{j+1}-f_j)X)$. Bounded second derivatives show that the action along this transformation has second derivative bounded in absolute value by $CK\beta/\ell$. For the conditional probability $\nu$ in (12), Taylor's formula in both signs and the arithmetic–geometric mean inequality give, for any event $D$,
```math
 \tfrac12[\nu(R_tD)+\nu(R_{-t}D)]\ge e^{-CK\beta t^2/\ell}\nu(D).
```
Take $D$ to mean that the mixed face at $e_i$ is within $L/\sqrt\beta$ of identity. Only the one edge of this face in the chosen 12-layer changes. Each image of $D$ is disjoint from $D$ at $t=3L/\sqrt\beta$ once this is below the injectivity radius. Indeed the face moves by exactly this distance under left or right multiplication up to conjugation. Hence $\nu(D^c)\ge e^{-9CKL^2/\ell}\nu(D)\ge \nu(D)/2$ for $\ell$ sufficiently large. The conditional expected number of exceptional indices is at least $\ell/16$.

In both cases the conditional probability of at least $\ell/64$ exceptional indices is at least $1/64$, by the bound $\ell$ on the total count. No conditional independence of those indices is needed. Let $J$ here denote the event of at least that many exceptional indices. We have proved
```math
 \Pr\{\text{all crossed links unprotected}\}\le64\Pr(J).                          \tag{13}
```
The right side uses the actual Wilson ensemble.

If $\ell/128$ indices have an oversized face, these involve at least $\ell/256$ distinct faces, because each paired face is counted at most twice and the mixed faces are distinct. Of the three possible orientations some orientation contributes at least $\ell/768$ distinct faces. The probability of this alternative is at most $2^{3\ell}(C e^{-c_1 L^2})^{\ell/768}$ by (9) and a union bound over subsets. Otherwise at least $\ell/128$ indices satisfy $S_{e_i}$. Among them select at least $\ell/256$ pairwise nonconsecutive indices. Such edges share no plaquette. In the paired plane this follows from simplicity of the dual path, and in every other plane a face contains at most one edge from this layer. Thus (11) gives probability at most $2^\ell[C(1+L)\delta^{d-1}]^{\ell/256}$ for this alternative. Taking $L$ sufficiently large for the first term, then $\delta$ sufficiently small for the second, then $K$, $\beta_0$ and $\ell_0$ as required proves (8) with any prescribed rate.

For the crossing assertion, label vertices in the square by whether a path of protected edges inside it connects them to the left side, counting the left side itself as connected. If no protected crossing exists, all right-side labels are zero and all left-side labels one. Across edges whose labels differ, draw dual bonds. All interior dual degrees are even and there are odd numbers of ends at both top and bottom, with none on either side. Some simple dual path therefore joins top to bottom through unprotected edges. Its length is at least $n$. There are at most $C n\,4^\ell$ candidates of length $\ell$. Apply (8) with rate larger than $c+\log 4+1$ and sum. $\square$

**What this rules out.** A proof by eliminating the paired faces and showing that positive interaction marks rarely connect distant regions cannot start unchanged at large isotropic $\beta$. An auxiliary variable may adapt all the paired Wilson couplings, and even this freedom leaves (8) in force. The result concerns the latent graph in (7). Its large connected sets do not give a lower bound on a physical covariance. Cancellations after conditioning, or a different type of expansion, remain available. The simpler local obstruction is also useful. At a vertex touched by no mark, applying a gauge transformation there only in directions 1 and 2 preserves (7) and makes a mixed plaquette based there Haar. By averaging, the total variation distance of its law from Haar is at most the probability of a mark touching that vertex. Under (1) this is at most $b$. Under the true weak isotropic action that distance tends to one by (9). Compare the partial-gauge argument for bare mixed couplings in [Abdul-Hadi, *Separation of mixed-loop laws*, Theorem 1](https://github.com/nazeeh111/open-physics/blob/c42e45f893d091fb63eab24c57572e74dd11c013/problems/yang-mills-existence-mass-gap/paper/mixed-loop-laws.tex).

## 6. Persistence under weak-coupling blocking

The proof of Theorem 3 uses two testable properties of the marginal. There is no requirement that the marginal behind (7) itself be a bare Wilson law once those properties have been proved.

**Corollary 4.** Consider a family of marginal link laws with a parameter $b\to\infty$, and let $L=L(b)>1$ satisfy $L=b^{o(1)}$. Suppose the following bounds hold uniformly in the boxes of interest.

* For any $k$ distinct plaquettes of one orientation, the probability all have distance above $L/\sqrt b$ is at most $p_b^k$, with $p_b\to0$.
* Conditional on auxiliary predictions, links are independent with density bounded by $C b^{d/2}$ relative to Haar. Alternatively it suffices that the conditional densities on any family of mutually non-cofacial edges, given the complement, be bounded by $(C b^{d/2})^k$ for $k$ edges.

For any fixed $a>0$, conclusion (8) holds in every representation (7) for sufficiently large $b$ and $\ell\ge C_a(1+L)^6$. The constants can depend on the group, metric and density bound.

Indeed (11) only uses the density bound and geometric volume. In the first version of the second assumption also condition on the complementary links, then average out the predictions. Set $\delta=c_a(1+L)^{-2}$ with $c_a$ sufficiently small, use $K=C/\delta^2$ in (12), and take $\ell$ larger than a fixed multiple of $K L^2$. The choices in (13) now work verbatim. The predictions in this corollary need have no relation to the auxiliary variable $M$ of (7).

### Application to the October represented histories

Here is a source-level specialization of Corollary 4. The input is a history satisfying the October **Selected** and **Poetry** bounds described below, on the same group and parameters, with a fixed positive noise penalty. The argument relies on an interpretation of those upstream records. The existence predicate alone would be insufficient. No marked-source comparison or topological repair theorem from the private work is needed. The argument uses an unmarked chessboard calculation related to [*Conditional localization of gauge observables at a fixed block scale*, one-grid lemma and source discussion](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/conditional-locality.tex#L961-L1036). This calculation keeps separated **plaquettes**, rather than selecting separated boxes of a size growing as a power of the inverse coupling.

The relevant definitions were read at [319ecd5274, October archive](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM). They are stated here to fix the interface.

* [ConstructionRun, lines 14–31](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L14-L31) chooses a specific run before the extraction. [Funded, lines 60–73](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean#L60-L73) includes the stage bounds, and [Makes, line 45](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Construction.lean#L43-L51) includes selection of the Wilson history.
* [Scale, lines 28–83](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Lattice/Scale.lean#L28-L83), [History, lines 45–155](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean#L45-L155), and [Offstage and Poetry, lines 12–27](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Therm/Request.lean#L12-L27) give a physical period divisible by four, meshes $a_{j+1}=a_j/L_j$ for integer ratios at least three and
```math
 b=b_j=\bar\beta+s\log(1/a_j),\quad H=H_j=e^{(\log\log b)^2},
 \quad t=H/\sqrt b,\qquad s>0 .
```
  The coefficient at level $j$ lies in $[b_j/2,2b_j]$. The profile index $J_j$ tends to infinity with $J_{j+1}\le J_j+1$. We have $L_j\le\log b_j$, $J_j\le\log b_j$, and $L_{j-1}\ge 2^{J_j^2}$ by the logarithmic cost restriction and lower bound one on the column parameter. In particular $J_j+1=o(L_{j-1})$, $b_{j+1}\sim b_j$ and $H=b^{o(1)}$ grows faster than any fixed power of $\log b$.
* [History, lines 165–244](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean#L165-L244) specifies the represented density, exact push at every step and the bare Wilson law at the finest index $N$. [Block, lines 35–77 and 114–142](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Block.lean#L35-L142) gives site tags followed by edge tags and finally independent Wilson noises applied to the predicted links. The noise parameter is the fixed positive penalty times the incoming coefficient, so its density is at most $C b^{d/2}$ for $j<N$. [Patch, lines 51–56 and 102–185](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Patch.lean#L51-L185) gives the local stencil. Each step to level $k$ needs at most $C(J_{k+1}+1)a_k$ physical distance including both endpoints and the connector. Summing towards $N$ using $a_{k+1}\le a_k/3$ gives radius $C'(J_j+1)a_j$ for a level-$j$ plaquette, including all random choices. Conditional on the finest field, disjoint stencils therefore use independent auxiliary variables. The signed-coordinate and translation symmetry of the step densities transports their conditional probabilities under site reflections.

For clarity, the two estimates on the represented density needed for the argument are derived next. Let $V$ be the number of level-$j$ sites and remove the additive constant proportional to $V$ in the exponent. The unnormalized density is $e^{-S}G_0$ with $S$ the principal and regular additive terms and $G_0$ the sum of products of forced activities. Write $N_t$ for the number of plaquettes with chord above $t$. At large $j$, uniformly for $N>j$ and all periods,
```math
   0\le e^{-S}G_0\le \exp(CV-c H^2 N_t/\log b),\qquad
   \int e^{-S}G_0\,dU\ge \exp[-C V(1+\log b)^C].                                 \tag{14}
```

* [PathActions, lines 38–58, 84–110 and 139–242](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/PathActions.lean#L38-L242) gives a nonnegative square term and clipped cost for each face. A chord $u>t$ contributes at least $(b/2)c_{\rm lin} t u\ge cH^2/\log b$ because $c_{\rm lin}^{-1}=O(\log b)$. The average over signed axes preserves this count. The [masks](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Masks.lean#L32-L75) restrict each nonzero degree-$k$ atom to slots with chord at most $t$. Each transported curvature has norm at most its chord. Using the coefficient bounds gives at most $C b\log b\,(t^3+t^4)+2H^{1/J_j}t^2=o(1)$ per site for the signed cubic, quartic and quadratic contributions in absolute value. The **clipped cost itself** is used here. There is no assumption of a bare Wilson density at intermediate levels.
* [Activities, lines 98–135](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Activities.lean#L98-L135) and [ActivityBounds, lines 40–83](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/ActivityBounds.lean#L40-L83) bound the additive term by $Vb^{-11/10}$ and the sum of absolute suprema of forced activities by $V\exp(-H^{1/5})$. Nonempty forced supports ensure each appears in at least one site sum. Dropping compatibility restrictions and summing over subsets bounds $|G_0|$ by the exponential of that sum. Nonnegativity of the full density follows from the push identity. On the set where all links lie within $c/\sqrt b$ of identity, all flags vanish, $G_0=1$, and the square terms cost at most $C(\log b)^2$ per site by the row bound. The direct term is bounded using its coefficient at most one by the zero-frequency metric identity. The Haar cost of the restriction is at most $C V(1+\log b)$ on the negative log scale. This proves (14).

Take $L=C_0 H$ with $C_0$ large enough that distance above $L/\sqrt b$ implies chord above $t$. Tile at level $j$ in cells of side $D=L_{j-1}$ in level-$j$ units. Their number per axis is divisible by four. For an event at one face lying farther than its stencil radius from the cell boundary, pull back its conditional probability $f$ to the fine Wilson measure. The site-reflection chessboard estimate says that for such functions on distinct cells
```math
 \mathbb E\prod_i f_i\le \prod_i(\mathbb E\mathcal R f_i)^{1/m},
```
where $\mathcal R f_i$ fills the torus by successive reflections of the same function in all seams, and $m=V/D^4$ is the total number of cells. To see this, integrate a slab between adjacent seams at fixed seam links, splitting seam action equally. The trace of the cyclic product of the slab kernels is bounded by the product of their Schatten norms at the even slab count. The relevant trace for each norm alternates that slab with its adjoint, hence is the reflected repetition. Divide by the unmodified partition function. Repeat independently in each coordinate. Bounded tests give bounded kernels at every finite regulator.

By the stencil independence and reflection symmetries this repeated product averages to the probability of $m$ distinct oversized level-$j$ plaquettes. By (14) its $m$-th root is at most
```math
 \exp\{ C D^4(1+\log b)^C-cH^2/\log b\}\le \exp(-H^{5/3})
```
eventually. Among $k$ distinct prescribed plaquettes choose a subcollection separated by more than $3D$ in maximum norm of size at least $c k/D^4$ by greedy selection. Shift the cell grid by an integer level-$j$ offset putting at least half of them at the required margin, possible because $J_j+1=o(D)$. They occupy distinct cells with disjoint stencils. Applying the preceding estimate gives the first input to Corollary 4 with
```math
                         p_b=\exp[-c H^{5/3}/D^4]\longrightarrow0 .
```
The argument works for an arbitrary number $N-j$ of preceding blocking steps, including mesh removal at fixed physical period through uniform finite-regulator estimates. At $j=N$ Theorem 3 applies directly. The conclusion concerns **any representation of the finite level-$j$ marginal of type (7)**. It does not assert that an infinite-volume mark disintegration exists without additional convergence analysis. If the exact bound holds at every finite regulator, every weakly limiting law of the binary protection variables inherits its finite crossing bounds.

Thus, under these explicitly identified represented-history inputs, the obstruction persists down to any sufficiently fine fixed level and up to all distances available on that grid above $C_a(1+H_j)^6$ in its lattice units. The lower end in physical units is $C_a a_j(1+H_j)^6\to0$. The argument allows every compact connected simple group for which those input records are available. A genuinely different change of variables, a signed cancellation argument, or a further coarse evolution outside the weak-field range could evade it. The sign information discarded in (14) is sufficient for the obstruction and supplies no positive physical gap.

## 7. The physical readout would need its own estimate

Suppose an exact change of variables to spacing $a_*>0$ in physical units supplies a retained law satisfying (2) in infinite volume with constants as there, or supplies finite-box approximations with those estimates passing to the same phase in the required limits. Let the reflected and positive-time representatives of a fixed physical word be $X,Y_k$, separated by $k$ retained time steps up to a fixed offset. Write $V$ for the entire retained field. Here is a sufficient condition on the original integrals, with expectations and norms taken before any limits in which they are needed.

* The conditional expectations $M_X=\mathbb E[X\mid V]$ and $M_{Y_k}=\mathbb E[Y_k\mid V]$ have $L^2$ norms at most $C_X$, and admit approximations supported within radius $D$ of the respective readouts with $L^2$ errors at most $C_Xe^{-\kappa D}$.
* The integrated conditional covariance has modulus at most $C_X e^{-\kappa k}$. This controls what was discarded. A bound on its absolute value inside the expectation is sufficient.
* The estimates hold at a common rate $\kappa>0$ for a total family of physical words. Constants and diameters of the original word supports may depend on the word. The reflected covariance in the prescribed continuum and volume limits is the heat pairing on the vacuum complement of that **same** phase, after a fixed nonnegative padding if needed. The rate and matching scale are independent of the regulators. At a finite torus fixed lag is considered only for periods large enough to avoid wraparound in the supports and the estimate.

Indeed
```math
 \operatorname{Cov}(X,Y_k)=\operatorname{Cov}(M_X,M_{Y_k})
                  +\mathbb E[\operatorname{Cov}(X,Y_k\mid V)] .
```
Up to errors $O_X(e^{-\kappa D})$, the first term is bounded by (2) on the two radius-$D$ approximations. Their vertex counts cost $O_X((1+D)^8)$, each diameter is at most $2D+O_X(1)$, and the distance is at least $k-2D-O_X(1)$. Thus their contribution is bounded by
```math
 C_X (1+D)^8 e^{-\eta(k-14D)}.
```
Choose $D=\lfloor k/32\rfloor$. After absorbing the polynomial, the common exponent per retained step can be taken as $\min(\eta/2,\kappa/32)$. In the averaged-mark version use the corresponding $L^4$ bounds and halve the first exponent. First remove the UV cutoff at each fixed admissible period, then take the chosen volume limit, keeping $k$ fixed. Only at that point send $k$ to infinity. By positivity of the spectral measures the common physical lower bound would be
```math
 m_0=\frac{\min(\eta/2,\kappa/32)}{a_*}.
```
For a word with padding $u_X\ge0$ a positive spectral interval strictly below $m_0$ would contribute a fixed positive constant times $e^{-k a_* m'}$ with $m'<m_0$, a contradiction. Boundedness of the spectral projections extends exclusion to the closure. Together with finite positive energy content and the vacuum statement this would imply the requested raw inequality with any physical $s,h>0$ and $r=e^{-m_0h}$. Neither the requisite retained law nor the matching estimates are established here at a common infrared scale. Theorem 3 in particular shows why an attempt that starts with sparse positive marks on the original isotropic lattice fails.


**Uniformity required for this implication.** Each word constant $C_X$ in the decay comparison must be bounded through both ordered limits for that fixed word. The retained shifts must act as the restrictions of the physical shifts, or all the required lag pairings must agree. Knowing only the compression of one time step is insufficient. Corollary 4 is conditional on its stated marginal hypotheses, including any product-noise, seam-reflection, schedule and interaction bounds needed to instantiate them on one construction.
There is a different sufficient bridge if a joint reflection-positive realization is available. If for each physical word $v$ some $e^{-u_vH}v$ lies in the closed physical subspace generated by positive-time retained words, and this subspace has a gap by the retained transfer argument, no rate of approximation is required. Indeed the spectral projection below the threshold kills the padded word by closedness and continuity, and $e^{-u_vH}$ is injective by functional calculus. This is an assertion about **one-sided physical vectors**. The next example separates it from measurable invertibility of a full Euclidean record.

## 8. An adversary with no loss of information

**Proposition 5.** A gapless, reflection-positive four-dimensional lattice field admits a finite-radius linear observation whose infinite record is independent Gaussian noise and determines the input exactly. No ignored random sector is needed. The best root-mean-square error in recovering one original component from a radius-$R$ box of the observation is at least $c/R$. A further causal recoding produces an exactly known compact gauge-invariant retained law with a positive nonvacuum spectral threshold and the same obstruction to local recovery.

Take 16 independent centered real massless Gaussian fields on $\mathbb Z^4$, indexed by the standard exterior algebra basis of $\bigwedge\mathbb R^4$. Their common covariance is the inverse of the positive nearest-neighbor Laplacian $\mathcal L$, with Fourier multiplier
```math
 \lambda(\theta)=\sum_{i=1}^4|e^{i\theta_i}-1|^2 .
```
The inverse multiplier is integrable in dimension four. For spatial momentum $p$ put $\cosh\omega(p)=1+\frac12\sum_{i=1}^3|e^{ip_i}-1|^2$. Direct substitution in the difference equation gives the time-$t$ covariance at almost every $p$ as
```math
                 G_t(p)=\frac{e^{-|t|\omega(p)}}{2\sinh\omega(p)} .
```
This is positive under time reflection by the rank-one factorization at fixed momentum. For the Gaussian hierarchy use the power series of the exponential on exponentials of linear smearings, or Wick products and symmetric tensor powers, to obtain reflection positivity. There is spectral weight at arbitrarily small positive energies since $\omega(p)\asymp |p|$ near zero. The heat pairing at a site decays as $t^{-2}$ up to constant factors by the same formula. The only zero-energy state in the Gaussian vacuum representation is the vacuum, because the one-particle measure has no atom at $p=0$, and sums of positive energies remain positive almost everywhere.

Let $a_i$ be exterior multiplication by the $i$th basis vector and $a_i^*$ its adjoint, and let $S_i$ be translation by one site. Define
```math
 D=\sum_{i=1}^4\big[a_i(S_i-I)+a_i^*(S_i^{-1}-I)\big].
```
The relations $a_i a_j+a_j a_i=0$ and $a_i a_j^*+a_j^*a_i=\delta_{ij}I$ give $D^*=D$, $D^2=\mathcal L I$. Consequently $Y=D\Phi$ has covariance identity and is independent standard normal at all sites and components. Conversely $\Phi=(D/\mathcal L)Y$ as an $L^2$ filter. Its multiplier has squared row norm $1/\lambda$ almost everywhere, making each coefficient row square-summable. Approximating that row by finite Fourier sums proves the claimed recovery in $L^2$ and hence measurability on the whole record. The equality follows in the same spectral representation from $D^2=\mathcal L I$ away from the single point $\theta=0$.

For the scalar exterior component at the origin, the coefficient of the temporal one-form component of $Y$ is a time difference of the Green function. At temporal distance $t>1$ its spatial Fourier modulus is $|G_t(p)-G_{t\pm1}(p)|$. For $0<|p|\le c/t$ this is bounded below by a positive constant, using $(1-e^{-\omega})/(2\sinh\omega)\to1/2$. Spatial Parseval gives squared norm at least $c' t^{-3}$ for those coefficients at time $t$. The independent future innovations at $t>R+1$ thus contribute conditional variance at least $c''/R^2$ even if the entire observation up to time $R$ is available. The full record makes the conditional variance zero. This quantifies exactly which locality estimate fails.

To avoid a trivial retained spectrum, here is an optional recoding using $SU(2)$. Arrange disjoint elementary 12 plaquettes at spatial base points $(2i,2j,k)$, repeated at all times. Start with four independent Gaussian coordinates of $Y$ per positive link. The measure spaces of one such link record and a Haar link are isomorphic up to null sets. For example turn the coordinates into independent uniforms by their normal distribution functions, interleave binary digits, then use the inverse coordinate distributions for a uniform point on $S^3=SU(2)$. For each chosen plaquette use the variables of its four links together. Under product Haar the sign $s$ of the real fundamental trace of its holonomy is a fair bit by the central transformation $-I$. The remaining data can be encoded by a uniform on $[0,1]$ independently of $s$ by sampling three links and the holonomy in the selected hemisphere and solving for the last link. All these maps can be chosen bimeasurable off null sets.

For each plaquette column convert its input to an independent uniform $U_t$ at each time. With $0<\epsilon<1$, put $p(s)=(1+\epsilon s)/2$ and let $s_t=+1$ when $U_t<p(s_{t-1})$, and $-1$ otherwise. Within the chosen interval rescale $U_t$ linearly to a fresh uniform to encode the remaining data of the four links. The recursion has a unique stationary causal version, since a uniform outside $[(1-\epsilon)/2,(1+\epsilon)/2)$ erases the initial sign, and the probability of $n$ consecutive failures is $\epsilon^n$. The sign and remaining data at time $t$ together with the previous sign recover $U_t$ exactly. Use the original sitewise Haar conversions on unused links.

The retained density uses only factors $1+\epsilon s_t s_{t+1}$ per chosen column, relative to product Haar in a finite time interval with stationary ends. This is gauge invariant. Its one-step transfer is a tensor product of two-state symmetric transition operators and refreshes of the unused variables. For a single column the two nonzero eigenvalues are $1$ and $\epsilon$. For all columns the nonzero spectrum on the vacuum complement is bounded by $\epsilon$, and a local sign realizes that value. This follows on finite products and then by density of finite-coordinate functions. The kernel is positive, giving reflection positivity, and yields a nontrivial lowest positive energy $-\log\epsilon$ in lattice time units after removing null transfer directions. The interaction oscillation is $\log((1+\epsilon)/(1-\epsilon))$ on a bounded support at bounded incidence, so (1) holds for small enough $\epsilon$ with all paired couplings zero. The coding radius now has an exponential tail. The lower bound $c/R$ for predicting the original field still holds since the retained past uses only past innovations.

These two laws agree with the observations by construction at **every** finite set of sites. The encoding does not identify positive-time Hilbert spaces, and it is neither the Yang–Mills hierarchy nor a proposed counterexample to the Clay statement. It tests the inference that a local observation with a measurable inverse and a nontrivial gapped transfer suffices by itself. It also distinguishes conditional covariance on the whole record from localization of its conditional means.

## 9. Replay checks and open questions

A finite exact check uses the six $\mathbb Z_2$ plaquette signs on a single free cube, two parallel paired faces and four mixed faces. The unweighted signs are uniform subject to product one. The positive sign has weight $M$ on each paired face and $W$ on each mixed face, the negative sign weight one. For the connected correlation between the two paired signs, the replica numerator vanishes separately for all 15 proper mixed subsets. The following standalone Python 3 calculation was run with exact rational arithmetic. It checks the normalization and the power on the marking probability, including a test outside the conservative global bound.

~~~python
from fractions import Fraction as F
from itertools import product
from math import prod

states = [(a,b,c,d,e,a*b*c*d*e) for a,b,c,d,e in product((-1,1), repeat=5)]
for M in map(F, (1,19,10000)):
    for W in (F(1000001,1000000), F(3,2)):
        weights = [M**s[:2].count(1) * W**s[2:].count(1) for s in states]
        Z = sum(weights)
        m = sum(w*s[0] for w,s in zip(weights,states)) / Z
        v = sum(w*s[0]*s[1] for w,s in zip(weights,states)) / Z
        assert 0 < (v-m*m)/(1-m*m) < (1-1/W**2)**4
        coeff = [0]*16
        for x,y in product(states,repeat=2):
            f = (x[0]-y[0])*(x[1]-y[1])
            if not f:
                continue
            w = M**(x[:2].count(1)+y[:2].count(1))
            h = [W**(int(a==1)+int(b==1))-1 for a,b in zip(x[2:],y[2:])]
            for mask in range(16):
                coeff[mask] += w*f*prod(h[j] for j in range(4) if mask >> j & 1)
        assert coeff[:-1] == [0]*15
        assert coeff[-1] == 2*(v-m*m)*Z*Z
~~~

For $\eta=\log4$, $D_\eta=3035/27$. The bound $64\cdot4^3(1-W^{-2})<(1+D_\eta)^{-1}$ holds for $W=1000001/1000000$ and fails for $W=500001/500000$. This is a finite arithmetic check of a sufficient threshold. It does not decide the dynamical question at larger couplings.

Three additional finite checks were run independently of the displayed cube arithmetic. The crossing dichotomy in §5 held for every one of the $2^{12}=4096$ protected subsets on a two-by-two square of faces. There were 2,752 protected left-to-right crossings. For the change of variables in (12), 1,152 successive signed plaquette rewrites using exact unit quaternions preserved the real trace. The sparse shift polynomial $D^2$ in §8 was expanded on each of the 16 exterior basis columns and yielded precisely the nearest-neighbor Laplacian. These checks test geometric conventions and algebra. They do not verify the uniform estimates.

**Independent challenges.**

1. In (7), give a positive marked representation of the weak isotropic law with subcritical protected crossings, or locate the first failed inference in (8)–(13). A genuine counterexample must supply the conditional density after marking, including its dependence on the supposedly unprotected links.
2. Check (14) against the exact source predicates and reproduce the pulled-back chessboard bound. The conditional comparison in §6 needs the same selected history, all relevant levels and uniformity in the period. No assertion is made for arbitrary abstract witnesses of a final existential predicate.
3. Derive a signed or conditional bound for the contribution of a crossing to the **normalized covariance**, despite the high probability of a protected crossing. The estimate would need to iterate over physical slabs, including couplings between their boundaries and the discarded variables. Crossing probability alone cannot do this.
4. Prove a bridge as in §7 for a common total physical family, or show that a substitute identifies the same positive-time state space. The example in §8 should fail the proposed substitute before using it in Yang–Mills theory.

The missing physical estimate remains open. This note neither derives the requested matrix inequality for the tuned isotropic continuum theory nor supplies an alternative continuum construction.
