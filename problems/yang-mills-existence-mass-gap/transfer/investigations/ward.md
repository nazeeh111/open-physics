# The physical stress of one November Wilson hierarchy

## Scope

This note addresses the same-theory question raised in [the independent review, D2](../review/records.md). It also identifies an exact signed stress comparison for the infrared problem. I use the source statements of the November matched run as external mathematical inputs. The arguments here are in ordinary mathematics. I have not compiled a new Lean proof of the analytic steps or independently repeated the upstream kernel build.

The physical Hamiltonian is the generator of real-time translations in a vacuum phase. It is neither a sampler generator nor the infinitesimal generator of an auxiliary oscillator. A factor of length times energy is dimensionless in units $\hbar=c=1$. A group, its representation, the tuning, the requested increasing volume sequence and the returned refinement are fixed before choosing the character. The estimates required to get a positive physical mass remain open for this interacting family.

**Reading guide.** Equation (7) uses one unitary for *every* physical word and its left extensions. Equation (19) computes a dilation contact term from the measured operator product expansion. For the main strict arithmetic comparison see (40)–(43) in §8. The anomaly gives a strictly positive term at every length, and a measured imbalance between orientations can offset it. Sections 5–7 analyze the remaining gapless possibilities. In particular, bounded $t^8G(t)$ and even a zero lower limit of $t^8 C(t)$ force a nonzero conformal stress limit along some sequence if the phase has no gap. Here $G$ is the reflected momentum-density pair and $C$ the connected stress-trace pair. Neither condition on these infrared observations is inferred from the short-distance laws.

## 1. One map for every left extension

Here and in the source table the base directory is [the November submission at c1bb5a5566b2bad9d593980d470439f815895317](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean). Earlier [ordered-fields](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/ordered-fields.tex) and [strong-locality](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/strong-locality.tex) manuscripts suggest the analytic architecture. Their October references cannot by themselves identify an object of the November run. The following chain uses the November terms directly.

| Object | Source and check |
|---|---|
| The chosen family and refinement | [PublishedLattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean#L12-L23), [issued and publicPick](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Integration/WilsonGraphPaperCorrelations.lean#L106-L127) and [matchedRun](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Construction.lean#L29-L104) use the same public choice $V$ evaluated on the requested period order. |
| Exact reconstruction data | [physicalHierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/CorrelationMatching/Construction/PhysicalHierarchy.lean#L14-L24) applies the phase construction with $F=V.\mathrm{pupil.last}$, $Q=V.\mathrm{pupil.P}$, $L=V.\mathrm{pupil.L}$, and $\mathrm{valid}=V.\mathrm{pupil.phase}$. We can exhibit these very terms when enriching the continuum predicate. There is no need to take a fresh choice from its proposition of nonemptiness. |
| The actual labels and vacuum | [Hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/Hierarchy.lean#L13-L29) uses the common label table, stress $F.\mathrm{sector.energy}$ and selected character $F.\alpha.\mathrm{atPoint}$. [ContinuumVacua](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/IssuedBridge/ContinuumVacua.lean#L12-L25) and [OriginalPhaseContours](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/IssuedBridge/OriginalPhaseContours.lean#L12-L28) assign the view of $L.\mathrm{actors}\ i$ to character $i$. The selected theory uses the equality $L.\mathrm{baseR}$ and its contour uses $L.\mathrm{baseB}$. |
| Field action and translations | [PublicView](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublicView.lean#L25-L60) uses the actor's domain, field, vacuum, translations and momentum projections. It does not build another Hilbert-space realization from equal scalar moments. |
| The map | [Almanac](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Pack.lean#L117-L132) fixes $U=L.J\,i$ from the actor Hilbert space onto the chamber of character $i$ and gives $L.\mathrm{links}\ i$ at that very $U$. The [isometry, translations and vacuum](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/Spectrum.lean#L101-L106) come from its acts clause. Surjectivity, simple vacuum and the continued charge come from [Completed](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Extension.lean#L44-L64) at the above $\mathrm{valid}$. |
| Equality on all words | [Attachment.traces](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Next/BOUNDARY/Core.lean#L154-L175) supplies the vector limit for **every** sentence, in the same chamber, with the same $U$. The auxiliary map for joint smearing may depend on the word length and label tuple. Its values on tensor tests are the actual products. |
| Energy | [Attachment.projections](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Next/BOUNDARY/Core.lean#L198-L210) and [bHeat_pair](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Projection.lean#L91-L102) use this $U$ and the core $L.\mathrm{cores}\ i$. By polarization, $K_r=U^*E_r U=e^{-rH}$, with $E_r$ the chamber semigroup. |

The enriched statement concerns the named fields of this run. It would be a stronger and unwarranted assertion that an arbitrary implementation of the public existence predicate provides an internal chamber with these additional bounds.

### 1.1. Recovering all field products from slabs

Use the above unitary to work in the actor space. Fix once a pair of auxiliary objects from the linked clause of $L.\mathrm{links}\ i$. For each label $v$ and real $r>0$, write $B_r(v)$ for the conjugate by $U$ of its centered insertion of width $2r$. Centered here means located midway in the interval. It does not subtract a vacuum mean. The auxiliary spread need not definitionally equal $L.\mathrm{spreads}\ i$. On every valid slab both act identically on the total set of planted future words by [Spread.reads](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OS/Slabs.lean#L101-L148), hence agree as bounded operators there. The [concretization](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/Tall.lean#L17-L26) is linear in the common labels. A label admits a finite-grade representative. Replacing a raw representative by one with the same class preserves every separated sandwich of a slab between two planted words by [Table.agrees](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Lift.lean#L18-L37) and the retained quotient of the character. The [reflected adjoint of a raw representative](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Euclid/Null.lean#L165-L171) thus realizes the actor's adjoint label by the induced adjoint in $L.\mathrm{cores}\ i$.

Slab concatenation, the empty slab, the reflected adjoint and [Almanac.copy](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Pack.lean#L196-L206) now give

```math
B_{r+u}(v)=K_uB_r(v)K_u,\qquad
B_r(v)^*=B_r(v^\sharp),\qquad
\|B_r(v)\|\le C_v r^{-p_v}\quad(0<r\le1).
\tag{1}
```

For the last inequality use [the buffer and radius definitions](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/OS/Slabs.lean#L19-L31) on one letter with buffer $r$. Bounds can be common over characters for a fixed finite list of labels. There is no uniformity in the engineering grade here.

Let $\Pi_I$ denote spectral projection on a bounded energy interval $I$. Define a compatible family of point forms by

```math
\Pi_I X_v\Pi_J=\Pi_I e^{rH} B_r(v)e^{rH}\Pi_J .
\tag{2}
```

The inverse heat is used only on bounded intervals. Independence of $r$ follows from (1), and on $P_b=\mathbf1_{[0,b)}(H)$ the choice $r=(1+b)^{-1}$ gives norm at most $e^2 C_v(1+b)^{p_v}$. Translate by the actor's representation $W(x)$ and smear with a Schwartz test $f$. Write $A_v(f)$ for the result. On bands $[m,m+1),[n,n+1)$ its rectangular blocks have norm at most

```math
C_{v,N}(\|f\|_1+\|\partial_0^N f\|_1)
(1+m+n)^{p_v}(1+|m-n|)^{-N}.
\tag{3}
```

For $m\ge n+2$, the map $Z\mapsto H_m Z-ZH_n$ on bounded blocks has inverse $Y\mapsto\int_0^\infty e^{-uH_m}Ye^{uH_n}\,du$ of norm at most $(m-n-1)^{-1}$. Integrate by parts $N$ times on the translated orbit. For the opposite ordering use the adjoint. For neighboring blocks integrate directly. All bounded-window translations are norm continuous by the forward cone. With $\mathcal D=\bigcap_{k\ge0}\mathrm{Dom}(1+H)^k$ the estimate implies

```math
\|(1+H)^k A_v(f)\xi\|\le C_{v,k,f}\|(1+H)^{k+p_v}\xi\| .
\tag{4}
```

In fact multiply (3) by $(1+m)^k/(1+n)^{k+p_v}$, use $1+m\le(1+n)(1+|m-n|)$ and sum rows and columns with $N>k+p_v+2$. Thus the field and its formal adjoint map $\mathcal D$ continuously into itself. By comparing all band rectangles,

```math
\int f(x)W(x)B_r(v)W(x)^*\,d^4x=K_r A_v(f)K_r .
\tag{5}
```

In particular the right side is bounded. This is not yet the identification with the physical field.

For a finite word $w=((v_1,f_1),\ldots,(v_k,f_k))$, let $\Psi_w$ be its physical vacuum vector. In the source's [ordered heat recipe](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/Tall.lean#L28-L93), the heights are $j\epsilon$, $1\le j\le k$, and $r=\min(\epsilon,1)/8$. It suffices throughout to take $0<\epsilon<1/8$. The interval before the first letter has length $\epsilon-r$ and all internal intervals length $\epsilon-2r$. The imaginary time sign is fixed by [sideways and composition](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Heat/Imaginary.lean#L24-L28) and [the unit translation orbit](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Heat/Lift.lean#L50-L68). Explicitly $-iz$ for $z=t+iu$ gives $u-it$, so a positive interval contributes $K_u$ with **positive real-time** evolution $e^{itH}$. The spatial and real-time increments are $W(x_{j-1})^*W(x_j)$ with $x_0=0$. They commute with heat and the last inverse fixes the vacuum. The [tensor test](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Distribution/Product.lean#L139-L146) therefore integrates each conjugated $B_r$ independently. Fubini is valid at fixed $\epsilon$ with bound $\prod_j\|B_r(v_j)\|\|f_j\|_1$.

Write $\overline B_{r,j}$ for the integral in (5) on letter $j$. Applying $U^*$ to the actual vector limit of Attachment.traces and substituting (5) gives

```math
\begin{aligned}
\Psi_w &=\lim_{\epsilon\downarrow0}
K_{\epsilon-r}\overline B_{r,1} K_{\epsilon-2r}
\overline B_{r,2}\cdots K_{\epsilon-2r}\overline B_{r,k}\Omega \\
&=\lim_{\epsilon\downarrow0}
K_\epsilon A_{v_1}(f_1)K_\epsilon A_{v_2}(f_2)\cdots
K_\epsilon A_{v_k}(f_k)\Omega\\
&=A_{v_1}(f_1)A_{v_2}(f_2)\cdots A_{v_k}(f_k)\Omega .
\end{aligned}
\tag{6}
```

The expression for one letter has only the first interval and insertion. The empty word gives the vacuum. The second limit holds in every seminorm of $\mathcal D$ by (4) and induction from the right, since $K_\epsilon$ is contractive in all those seminorms and converges to the identity on each fixed smooth vector. This is crucial when a left letter is unbounded.

The quantifier order in the input is

```math
\text{one }U,\quad\text{one linked pair},\quad
\forall w,\quad \text{the ordered limit is }U\Psi_w.
```

The actor's [definition of word evaluation](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Fields/System.lean#L22-L45) starts at its own vacuum and applies the head field to the vector of the tail. Its totality clause makes the physical domain precisely the span of those vectors. Apply (6) to $w$ and to the entire extended word $(v,f)::w$, using the **same** $U$, linked pair and point form (2). Their rightmost $k$ factors agree. With $\Phi_v(f)$ the field in PublicView this proves

```math
A_v(f)\Psi_w=\Psi_{(v,f)::w}=\Phi_v(f)\Psi_w .
\tag{7}
```

The argument for arbitrarily many left extensions is the same because (6) holds for every list length. In particular it never requires an unbounded physical operator to be continuous on convergent Hilbert vectors. Agreement of two-point vacuum functions by itself would not give (7).

### 1.2. The local spectral projections

Here is a proof of the additional functional analysis needed by the [compact measurement argument](distant.md#3-paying-for-rare-configurations). Write $L_0=1+H$, and use the domain $\mathcal D$ of (4). The physical span of product words is dense in $\mathcal D$ with its smooth topology. First insert smooth compact cutoffs of $H$ that tend to one. A fixed such cutoff maps the Hilbert space continuously into $\mathcal D$, so density in Hilbert norm suffices before that cutoff. On a product word the cutoff is an integral of common time translations against a Schwartz function. The translates are words and are continuous and bounded in every smooth seminorm, so truncation and Riemann sums give the required approximation. Compact spacetime tests can replace Schwartz tests by (4). In particular $\overline{A_v(f)}$ taken from $\mathcal D$ equals the graph closure from the physical product-word domain. Joint Schwartz tests give no new problem. Tensor approximation, the joint norm kernel and all its common time derivatives give convergence in $\mathcal D$ and (4) gives convergence after every finite left extension.

Fields with compact spacelike separated supports and their formal adjoints commute on the original domain and hence on $\mathcal D$ by continuity. This holds for small independent time translates. To pass to bounded local measurements, consider one such operator $A$ with formal adjoint $A^\sharp$ and its translates $A_t=e^{itL_0} A e^{-itL_0}$. Choose smooth $f\ge0$ of mass one with small compact support and $|f'|\le C_\theta f^{1-\theta}$ for every $0<\theta<1$, for example a normalized dilation of $e^{-1/(1-t^2)}$ on $|t|<1$. Define on $\mathcal D$

```math
B=1+\int f(t)A_t^\sharp A_t\,dt,\qquad
b(\xi)^2=\langle\xi,B\xi\rangle .
```

**Inverse estimate.** This $B$ maps $\mathcal D$ bijectively onto itself. On energies $L_0\le dR$ for any fixed $d\ge1$, (4) bounds $b(\xi)$ above by $C_d R^p\|\xi\|$ and below by $\|\xi\|$. Every commutator $\operatorname{ad}_{L_0}^j B$ costs at most $C_{d,j}R^{2p}$ as a form on these bands by transferring the derivative to $f$. The first commutator has the additional bound

```math
|\langle\xi,[L_0,B]\zeta\rangle|\le C_d R^{1/2} b(\xi)b(\zeta).
```

Indeed Hölder's inequality gives $\int |f'|\|A_t\xi\|^2 \le C b(\xi)^{2-2\theta}R^{2p\theta}\|\xi\|^{2\theta}$, and we take $2p\theta\le1/2$. For smooth compact $\chi$ this implies

```math
|\langle\xi,[B,\chi(L_0/R)]\zeta\rangle|
\le C_{\chi,d}R^{-1/2} b(\xi)b(\zeta).
\tag{8}
```

To see it, differentiate $b(e^{itL_0/R}\xi)^2$ and obtain growth by at most $e^{C|t|/\sqrt R}$. For $|t|\le\sqrt R$ the integrated commutator with $e^{itL_0/R}$ is therefore bounded by $C|t|R^{-1/2}b(\xi)b(\zeta)$. For larger times use the crude polynomial bound and rapid Fourier decay of $\chi$. Separately, between dyadic bands $[2^{j-1},2^{j+1}]$ and $[2^{l-1},2^{l+1}]$ with $|j-l|\ge4$, the block of $B$ is bounded by $C_N2^{-N\max(j,l)}$ for every $N$. This follows by applying the inverse difference map used in (3) to the higher commutators just bounded.

For $v\in\mathcal D$, solve the compressed equation $PBPu=Pv$ on $P=\mathbf1_{[1,m]}(L_0)$. This is a bounded inverse problem with $\|u\|\le\|v\|$, regardless of any infinite multiplicities. Let $\chi_j=\chi(2^{-j}L_0)$ form a smooth partition of unity for $L_0\ge1$ with $\chi$ supported in $[1/2,2]$ and $j\ge0$. Put $X_j=b(\chi_j u)$. Testing the equation against $\chi_j^2u$, expanding $u=\sum_l\chi_l u$ in the commutator and dividing by $X_j$ if positive, (8) and the far-band bound give

```math
X_j\le\|\chi_jv\|+C2^{-j/2}\sum_{|j-l|<4}X_l+C_N2^{-Nj}\|v\|.
```

After multiplication by $2^{kj}$, the middle term is at most half the supremum of these weighted $X_j$ for all sufficiently large $j$ depending on $k$. Use the crude bound for the remaining finitely many indices. This bounds the supremum independently of $m$. The estimate with $k+1$ summed geometrically gives $\|L_0^ku\|\le C_k\|L_0^{k+1}v\|$. A weak subsequential limit is in $\mathcal D$ by testing all bounded energy cutoffs and satisfies $Bu=v$ by testing the equation against bounded-energy vectors. The lower bound one gives injectivity, and the inverse is continuous on $\mathcal D$. The closed symmetric extension obtained by graph closure has closed dense range, hence an everywhere-defined bounded symmetric inverse. It is self-adjoint.

**Recovering the original field.** Diminish the support of $f$ to $(-\epsilon,\epsilon)$, with resulting operator $B_\epsilon$. Write $R_\epsilon=\overline B_\epsilon^{-1}$ and $S_\epsilon=\int f_\epsilon(t) A_t R_\epsilon\,dt$ on $\mathcal D$. These operators and their bounded adjoints preserve $\mathcal D$. For $u_\epsilon=R_\epsilon v$,

```math
\|u_\epsilon\|^2+\|S_\epsilon v\|^2
\le\|u_\epsilon\|^2+\int f_\epsilon\|A_tu_\epsilon\|^2
=\langle u_\epsilon,v\rangle .
```

Any weak limit $(u,w)$ of $(u_\epsilon,S_\epsilon v)$ for smooth $v$ belongs to the graph of $\overline A$. In fact inserting $e^{-itL_0}$ in both averaged components gives pairs in that graph, with difference tending weakly to zero by the bound and strong continuity on the fixed test vector. The graph is weakly closed. Testing $B_\epsilon u_\epsilon=v$ against a smooth vector $z$ and using uniform convergence of $A_tz$ to $Az$ gives $\langle z,v\rangle=\langle z,u\rangle+\langle Az,w\rangle$. Thus $u=(1+\overline A^*\overline A)^{-1}v$ and $w=\overline A u$. The displayed inequality and equality of the limiting norms imply strong convergence of the two operators, first on smooth vectors and then everywhere.

For two spacelike separated fields their time averages, inverses on $\mathcal D$, and adjoints commute across the pair for all sufficiently small independent averaging radii. This follows by commuting the basic operators through the averages and using bijectivity on the smooth domain. The bounded operators therefore commute globally. Passing to weak operator limits one field at a time preserves these commutations, also for adjoints. The limiting $R$ determines the spectral projections of $|\overline A|$ and the polar part of the limiting $S$ equals that of $\overline A$, since $x/(1+x^2)$ is positive for $x>0$. Hence the von Neumann algebras generated from these polar parts and projections are local. Translation covariance follows by closure from (7). The projection onto the global cyclic subspace of the vacuum lies in their commutant. It preserves each closed field domain and commutes with its action there. It fixes all compact words, which are total, so this projection is one.

This argument establishes the property used in the rare-event estimate without imposing essential self-adjointness on the individual real smears. It gives closed symmetric realizations for those smears, with bounded-energy vectors in their domains by (4).

### 1.3. Charge and positive spectral measure

Use the last axis of the source as time, called $0$ below. In [the tensor convention](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Tensor.lean#L19-L33),

```math
T^{\rm M}_{00}=T^{\rm E}_{00},\quad
J_i=T^{\rm M}_{0i}=iT^{\rm E}_{0i},\quad
T^{\rm M}_{ij}=-T^{\rm E}_{ij}.
```

These are identities of labels after continuation. The [continued stress record](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PhaseAwards.lean#L27-L70) applies [Stress.force](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/EveryPhase/Implement.lean#L80-L116) to the same $L$ and $i$. For translations take the constant Lorentz path and a unit spatial velocity. For the $ij$ rotation take the actual spatial rotation path and zero translation. The fixed cutoff ball in the commutator formula can enclose the full causal shadow of any fixed compact word during the compact charge time interval. The derivation on products then follows by the product rule. A radial-in-space test on $J_i$ kills the orbital part of the rotation, leaving the mixed component $J_j$ up to sign by the tensor law. A common compact time test of integral one is allowed. The field and its derivatives on the smooth domain agree by (7), and adjointness on that domain comes from (1) and (3).

For clarity, spatially invariant vectors are vacuum multiples by strong continuity of boosts. Otherwise a nonzero projection of one onto a compact positive energy interval on the rest axis would be orthogonal to each arbitrarily small nonzero boost of itself by spectral covariance. The energy projection at zero is already the vacuum line by Completed. Spatial rotations give $\langle J_i\rangle=0$. The marked Maxwell comparison of the actual two mixed slots gives a strictly positive short-distance reflected pair, so the orthogonal complement is nonzero in every phase. One compact interval of positive energy has nonzero projection by spectral exhaustion.

Finally (2) on the vacuum, the slab rules and the unitary identification of translations give the joint measure $\mu_i$ with

```math
 -\langle T^{\rm E}_{0i}(t,x)T^{\rm E}_{0i}(0,0)\rangle
=\int e^{-tE+i\mathbf p\cdot x}\,d\mu_i(E,\mathbf p),\qquad t>0 ,
```

with harmless reversal of spatial momentum under the opposite Fourier convention. For instance truncate both point blocks to bounded energy, where the measure is the diagonal spectral measure of the point vector, then exhaust the energy bands using exponential padding and (2). No choice of a spectral extension of a two-point function is needed. All assumptions listed in [§1 of the compact test](distant.md#1-a-source-that-measures-every-energy-scale) therefore follow for the named reconstruction from the specified upstream inputs and the arguments above. This is an analytic bridge to that criterion. A numerical value below its threshold does not follow.

## 2. A three-channel balance with a strict trace contribution

There is a useful way to isolate the exact loss of angular response that is needed. It uses the same Euclidean stress, a three-dimensional spatial average over components related by symmetry, and just one axis of separations. In a fixed phase use connected correlations, with scalar vacuum expectations subtracted. Write $T=T^{\rm E}$ and $\Theta=\sum_{\mu=0}^3 T_{\mu\mu}$. For $t>0$ evaluate all pairs at $te_0$ and $0$ and put

```math
A=\langle T_{00}T_{00}\rangle_c,\quad
G=-\langle T_{01}T_{01}\rangle,\quad
Y=\langle T_{12}T_{12}\rangle,\quad
B=\langle T_{00}\Theta\rangle_c,\quad C=\langle\Theta\Theta\rangle_c .
```

All five functions have physical mass dimension eight. The first three and $C$ are positive Laplace transforms, where positive refers to their measures. $Y$ uses a shear transverse to the axis. $G$ uses the same tensor component after exchanging a spatial axis with time, with the sign required by the reflection. Thus the same microscopic multiplet is to be used in both measurements.

### 2.1. Exact signs

Let $\Delta_\lambda f(t)=f(t)-f(\lambda t)$ for $\lambda>1$. Then

```math
0\le A\le3G,\qquad 0\le -B\le9G,
\tag{9}
```

and both inequalities still hold with every entry replaced by its difference. Here is a verification including the null orbit. A positive conserved symmetric tensor measure on the massive shell $\sigma>0$ has rest-frame spatial traceless and scalar projector weights $d\rho_2(\sigma)$ and $d\rho_0(\sigma)$. This follows by covariance, the two irreducible orthogonal rotation spaces at rest and conservation. The normalization of shell measure is $d^3p/((2\pi)^3 2E)$. One can disintegrate by first giving the positive matrix trace a strictly positive rapid weight to make its mass finite, disintegrating on $\sigma$, and dividing out the weight. Invariance on almost every fiber follows using a countable dense set of Lorentz transformations and compactly supported tests and then continuity on tests. On a given orbit, convolution of the covariant matrix measure with a smooth compactly supported function of Lorentz transformations of integral one reproduces it when the tensor action is included. This is a smooth density relative to invariant shell measure, by local sections of the transitive group action or integration in the group coordinates along the stabilizer. Thus evaluation at a rest representative is legitimate even for a singular measure in $\sigma$. At a punctured null momentum the range of the positive matrix carries a finite-dimensional unitary little-group action in a suitable inner product. Its null rotations are unipotent and therefore trivial on that range. In a null frame with $p,n$ dual and two transverse vectors $e_i$, their generators send $n$ to $e_i$ and $e_j$ to $\delta_{ij}p$. A symmetric two-tensor fixed by both is in the span of $pp$ and the metric. Conservation leaves only $pp$.

With $k=\sqrt{E^2-\sigma}$ on $0<\sigma<E^2$, write $d\lambda_j=\sigma^{-2}d\rho_j$. The massive contributions to the energy densities of $A,G,-B,C$ respectively, with the $\sigma$ integrals understood, are

```math
\begin{aligned}
a&=\frac{k^5}{12\pi^2}(d\lambda_0+2d\lambda_2),\\
g&=\frac{k^3}{36\pi^2}\big[E^2 d\lambda_0+(2E^2+3\sigma)d\lambda_2\big],\\
b&=\frac{k^3\sigma}{4\pi^2}d\lambda_0,\qquad
c=\frac{3k\sigma^2}{4\pi^2}d\lambda_0 .
\end{aligned}
\tag{10}
```

The formula for $b$ uses that a scalar polarization at rest is proportional to the spatial identity. Its trace is $-\sqrt3$ times the normalized amplitude in the Lorentz convention, while its boosted $00$ entry is $k^2/(\sigma\sqrt3)$ times that amplitude. The same boost gives $00$ squared projector weight $2k^4/(3\sigma^2)$ on traceless polarization. For $G$, sum all mixed directions. The two transverse squared weights contribute $k^2/\sigma$ on traceless polarization and the longitudinal term is the $00$ squared weight multiplied by $E^2/k^2$. Divide by three and use the angular shell volume $k\,dE/(4\pi^2)$. The null polarization contributes $A=3G$ and $B=C=0$. The vacuum atom has been subtracted.

For the massive terms $3g\ge a$ directly. In the scalar polarization $a/g=3(1-z)$ and $b/g=9z$ with $z=\sigma/E^2$. Thus in that channel $(a+9g+3b/2)/g=12+21z/2$. In the other channels the ratio lies between 9 and 12. The bounds are

```math
0\le A\le3G,\qquad 0\le-B\le9G,\qquad
9G\le A+9G-\tfrac32 B\le \tfrac{45}{2} G,
\tag{11}
```

including the corresponding difference bounds. Positivity of $e^{-tE}-e^{-\lambda t E}$ preserves the comparisons. Furthermore $g(E)/E^5$ is nondecreasing. Each massive integrand is a nonnegative multiple of $(1-z)^{3/2}$ or $(2+3z)(1-z)^{3/2}$ on $z=\sigma/E^2<1$, extended by zero when $z\ge1$. The null part is constant in this normalization. Hence, by the substitution $u=tE$,

```math
G(\lambda t)\le\lambda^{-6}G(t),\quad
9(1-\lambda^{-6})G(t)\le
\Delta_\lambda\big(A+9G-\tfrac32B\big)(t)\le\tfrac{45}{2}G(t).
\tag{12}
```

### 2.2. Three radial Ward equations

Spatial isotropy gives the remaining nonzero diagonal pairs in terms of

```math
\langle T_{00}T_{ij}\rangle_c=D\,\delta_{ij},\qquad
\langle T_{ij}T_{kl}\rangle_c=
F\delta_{ij}\delta_{kl}+Y(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}).
```

Here $D=(B-A)/3$ and $F=(C+A-2B-6Y)/9$. Differentiate the two-point function in a spatial direction by rotating the time axis toward that direction. The derivative is $1/t$ times the sum over the two tensor index pairs of the infinitesimal rotation. The separated translation conservation law gives

```math
\begin{aligned}
-t A' &=4A-B+6G,\\
-t G' &=4G-D+F+4Y
       =4G+(4A-5B+C+30Y)/9,\\
-t B' &=4B-C .
\end{aligned}
\tag{13}
```

For example the spatial terms in the first divergence are $A-D+2G$ per direction before division by $t$. In the second equation the coinciding spatial index gives $-2G+D-F-2Y$, and the other two indices each give $-G-Y$. These signs use the odd Euclidean mixed component. No coincident insertion occurs. The equations hold directly for the Wilson hierarchy by [StressWardLaws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/StressTensor.lean#L59-L93), point permutation symmetry and the derivative insertion rule.

Combining the equations eliminates the two diagonal channels on the right. Define

```math
P=A+9G-\tfrac32 B,\qquad S=C+12(Y-G).
```

Then

```math
-\frac{d}{d\log t}\big(t^8 P(t)\big)=\tfrac52 t^8 S(t) .
\tag{14}
```

The same equation holds after applying $\Delta_\lambda$ **inside** the factors $t^8$. In particular the only signed term in the measured response on the right is the difference of two orientations of the same off-diagonal stress. There is a strictly positive trace contribution. The anomaly coefficient in [TraceTest](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L171-L198) and [the all-phase short-distance comparison](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/FieldMeasurements.lean#L20-L27) imply

```math
t^8\log^2(1/t)\,C(t)\to3\dim\mathfrak g/\pi^4 .
```

Indeed the phase differences of the rescaled pair are bounded by a strictly positive power of $t$, and the one-point centering terms are bounded by compactness. Positivity and the positive leading coefficient imply $C(t)>0$ and $\Delta_\lambda C(t)>0$ at every $t>0$ in every phase. Equation (13) and (11)–(12) also give the exact relation

```math
-B(t)=t^{-4}\int_t^\infty u^3 C(u)\,du>0.
\tag{15}
```

Thus $-B(t)/C(t)\to1/4$ at short distance by integrating $u^{-5}/\log^2(1/u)$ near zero. These estimates use the physical, unrescaled stress and do not assign any sign to an unspecified beta function at large coupling.

### 2.3. A test with no vacuum subtraction

The [marked Maxwell limit](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L80-L108) gives limits $3d_G/\pi^4$, $2d_G/\pi^4$, $2d_G/\pi^4$ for $t^8(A,G,Y)$, with $d_G=\dim\mathfrak g$. The electric and magnetic axis contractions are respectively $-1/(\pi^2t^4)$ and $1/(\pi^2t^4)$ per color. The diagonal energy contains half the difference of three magnetic and three electric squares. Each shear has two nonzero independent terms. The time difference removes every constant, including any variance between phases. Put

```math
P_\lambda=\Delta_\lambda P,\qquad S_\lambda=\Delta_\lambda S,\quad
Z_\lambda=\frac{21d_G}{\pi^4}(1-\lambda^{-8}).
```

Integrating (14) gives the exact sum rule

```math
\frac{2}{5} Z_\lambda-\int_0^R t^7 S_\lambda(t)\,dt
=\frac{2}{5} R^8 P_\lambda(R).
\tag{16}
```

The improper integral is defined with a positive lower endpoint sent to zero last. Its existence at zero follows from the known limit, without asserting absolute convergence of the anisotropic term. At any positive lower endpoint the integral can be recovered by compact quadrature with all separations held fixed. Use either one phase or the ordinary periodic mixture, with the fixed-period mesh limits first and the chosen large-volume refinement second. The mixture obeys the same identities since every term can be read by differences of raw pairs. For individual phases use their own readings or the phase selection procedure of [§4 of the compact test](distant.md#4-what-can-be-charged-to-a-wilson-construction).

**Criterion.** In an individual phase, if the right side of (16) tends to zero as $R\to\infty$, the phase has a positive physical gap. By (12) this implies $R^8 G(R)\to0$. The compact probe of [Theorem 1](distant.md#1-a-source-that-measures-every-energy-scale) then tends to zero by summing its dilated terms, since $t^8G(t)$ is bounded on the whole positive axis using the marked Maxwell limit near zero. Theorem 1 applies by §1 above. Conversely a gap gives the limit by (11) and exponential damping. For the unselected mixture, the analogous vanishing implies a positive gap for almost every phase by the same estimate in the averaged Hilbert norm and Fatou's lemma. It does not imply a common gap or identify a designated exceptional character.

A sufficient condition formulated entirely with positive-lag diagonal responses is

```math
\int_{t_0}^R
\left(\frac{[S_\lambda(t)]_+}{45/2}
      -\frac{[-S_\lambda(t)]_+}{9}\right)
\frac{dt}{t\,\Delta_\lambda G(t)}
\ \longrightarrow\ +\infty .
\tag{17}
```

Indeed (11) gives a lower bound by the integrand for $S_\lambda/(tP_\lambda)$, and (14) integrates the logarithm of $t^8P_\lambda$. No particular decay rate is assumed in (17). For example a response $S_\lambda/\Delta_\lambda G\ge c/\log(t/t_*)$ at all sufficiently large times would suffice. If $S_\lambda\ge0$ eventually, its integral in the measure $dt/(t\,\Delta_\lambda G)$ can be finite only in the alternative with a **positive** limit of $t^8P_\lambda(t)$. This follows by the reverse comparison. The positive trace term alone cannot force divergence of that integral. A sign and a quantitative estimate of the shear difference through the infrared are missing.

### 2.4. One physical interval, controlled omitted modes

Fix $\ell>0$, put $t_n=\ell 2^{-n}$ and

```math
w_n=2^{4n}\exp\!\left[-\tfrac12\big((n-1)_+\log 2\big)^{3/2}\right],\qquad W=\sum_{n\ge0} w_n .
```

This $W$ is a finite positive number. Define

```math
\mathcal I_\lambda(\ell)=\frac1W\sum_{n\ge0}w_n
\int_0^{t_n} t^7 S_\lambda(t)\,dt .
```

The inner integral is taken first. The series converges because of (16) and the finite ultraviolet limit. For an explicit numerical $\eta>0$ from [the compact source bound](distant.md#3-paying-for-rare-configurations), the sufficient inequality is

```math
\mathcal I_\lambda(\ell)>
\frac25 Z_\lambda-\frac{18(1-\lambda^{-6})\eta}{5W^2}
\quad\Longrightarrow\quad m\ge1/\ell .
\tag{18}
```

To prove this, the reflected source of that test has squared norm $Q(\ell)$ after multiplication by $\ell^8$. The triangle inequality term by term gives

```math
\sqrt{Q(\ell)}
\le\sum_{n\ge0}w_n\sqrt{t_n^8G(t_n)} .
```

This uses that the positive-time bump in the $n$th summand lies at time at least $t_n/2$, and the spatial Fourier multiplier of its probability profile has modulus at most one. Cauchy–Schwarz, (12) and (16) then give

```math
Q(\ell)\le \frac{5W^2}{18(1-\lambda^{-6})}
\left(\frac25 Z_\lambda-\mathcal I_\lambda(\ell)\right).
```

This proves (18). Conversely, in a gapped phase the left side of (18) tends to $2Z_\lambda/5$ as $\ell\to\infty$, by summable domination and (16). In the phase average the same strict inequality proves existence of a phase satisfying the conclusion, provided the remaining physical requirements are verified there. It says nothing about a particular character of probability zero.

All constants in (18) are explicit, though the margin is exceptionally small. The infinite list of short-time samples cannot be deleted without an error allowance. If $R^8 P_\lambda(R)\le M$ for $0<R\le t_{N+1}$, then the omitted part of the **deficit** $2Z_\lambda/5-\mathcal I_\lambda(\ell)$ costs at most $2M\sum_{n>N}w_n/(5W)$. The short-distance input gives such a bound for some onset, without a worked numerical value of that onset. At the Wilson cutoff first use finitely many separated readings, remove the mesh and then take the chosen volume refinement. The short-time limit and the order of truncation come afterwards.

## 3. Dilation insertion with the contact coefficient fixed

The simple statement that the stress trace generates changes of scale needs care with contact terms. In this section I derive the local term for an off-diagonal stress against arbitrary *fixed separated* spectators on the specified November hierarchy. It gives a third way of reading the necessary infrared improvement. It uses the coupling and OPE matching of this run, not solely the Wightman axioms.

### 3.1. Identifying the free output at order zero

[MatchedRefinement](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching.lean#L20-L39) uses the same hierarchy in the geometric OPE and every measured test, including the all-radii Maxwell limit. The positive [Wilson coefficient](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/LatticeFields.lean#L11-L52) has precisely [the perturbative normalization](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/FormalConversion.lean#L13-L20). By [the definition of the reference](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/Reference.lean#L13-L45), its OPE is the reader satisfying the exterior characterization below.

Use the [measured frame](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/Measurement.lean#L21-L50) $L_{\delta,d}$ at radius $\delta$ and finite output degree $d$. The coupling tends to zero by its one-loop normalization and positive coefficient. The [correlation comparison on compact sets](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/Correlations.lean#L31-L71) at order zero and the [unmarked Maxwell comparison](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ScalingLimits.lean#L94-L114) concern the same measured slots. Thus the order-zero graph correlation is exactly the free Wick correlation on separated configurations. The reason no conversion terms remain is that the forward field conversion and its inverse have constant term the identity by [FormalConversion](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/FormalConversion.lean#L41-L95).

For a product of two homogeneous quadratic curvature fields of weight four, the reference order-zero OPE through weight four is given by the following Wick rule. Contract all legs across the two insertions for the constant coefficient. Contract one pair across them and Taylor expand the two uncontracted factors to their values at the center for the coefficient in degree four. There are no terms of positive degree below four for a compact group with nonabelian simple real Lie algebra. Indeed no adjoint linear function is invariant, and there is only one invariant color pairing up to scale. For the latter, the symmetric part of an adjoint-commuting endomorphism of the real Lie algebra has ideal eigenspaces. Its skew part $K$ has $\operatorname{ad}_{Kx}=K\operatorname{ad}_x$ both symmetric and skew because $K$ commutes with $\operatorname{ad}_x$. Thus $K=0$ by the vanishing center. Complexify and note that the trace pairing also survives disconnected components.

Here is a way to check the Wick rule directly against [the defining exterior characterization](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/MSOrdinaryOPE.lean#L20-L99). Take its perturbative order $k=0$ with two homogeneous inputs at relative positions $(y,0)$, $y\ne0$. Its auxiliary variable $T$ is minus the logarithm of the shrinking length. For degree zero the Wick formula and the empty spectator fix the scalar coefficient exactly, since its difference from the prescribed polynomial in $T$ tends to zero exponentially after division by $e^{8T}$. At degree four, with arbitrary separated spectators, subtract this constant channel and divide by $e^{4T}$. The Taylor error in the single contraction is $O(e^{-T})$ and the zero-contraction terms are $O(e^{-4T})$. The exterior error is $O((1+T)^k e^{-T})$ for some finite power $k$. The tested difference from the proposed weight-four coefficient is a polynomial in $T$ going to zero, so vanishes identically. The reference detection property for arbitrary spectators gives equality as a field at $T=0$. Multilinearity extends the result to input combinations. For inputs containing a lower-degree scalar multiple of the unit, the same reasoning gives the corresponding trivial product truncated through weight four. A finite-dimensional basis and compactness away from $y=0$ give uniform continuity and boundedness of these coefficient maps.

Consequently $\delta^8$ times the [measured OPE](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/OperatorProducts.lean#L17-L62) of the two **fixed** physical inputs $T_{ab}$, $T_{01}$, expressed in the measured output frame through weight four, converges uniformly on any compact annulus $0<c\le |y|\le C$ to the Wick output just calculated, with the corresponding free stresses as inputs. In detail put $v_\delta=L_{\delta,4}^{-1}T_{ab}$ and $w_\delta=L_{\delta,4}^{-1}T_{01}$. The coordinates $\delta^4v_\delta,\delta^4w_\delta$ converge to the corresponding free stresses. Use the order-zero estimate with $v_\delta,w_\delta$ as arguments. After multiplication by $\delta^8$, its error is bounded by a constant times the coupling times the two **scaled** norms, which are bounded. Multilinearity of the *reference* output moves the factors $\delta^4$ to each reference input. This uses no homogeneity of the physical coefficient map, which is not part of the [bare hierarchy signature](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/CorrelationHierarchy.lean#L43-L51). The actual refinement supplies multilinearity separately through [publicCoefficientLaws](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/Solution/OPECoefficients.lean#L26-L34). In this comparison the quotient and channel inclusions are the ones used in the measuredOPE definition.

### 3.2. A small spherical shell

Let $J^{\rm E}=T_{01}$. Let $\chi$ be real smooth, radial, compact and equal to one in a neighborhood of zero. For a fixed separated spectator word $V$ away from $x$ set

```math
D_\delta(x,V)=-\sum_{a,b}\int
\partial_a\big[\chi((y-x)/\delta)\big]\,(y-x)_b
\langle T_{ab}(y)J^{\rm E}(x)V\rangle\,d^4y .
```

**Proposition.** For each such word and configuration,

```math
\lim_{\delta\downarrow0}D_\delta(x,V)
=4\langle J^{\rm E}(x)V\rangle .
\tag{19}
```

The proof must control leakage into the identity and other scalar channels before inverting the moving frame. Translate $x$ to zero. Average against the character $\epsilon_0\epsilon_1$ of the finite group of independent coordinate signs $\epsilon_i=\pm1$ and the exchange of axes 2 and 3. The character is trivial on the exchange. Radiality and the exact tensor law imply that replacing $V$ by the corresponding character average of its rotated configurations and labels leaves $D_\delta$ unchanged. This is a finite average of separated tests. In the OPE expression it projects the **output at zero** onto the same character, by covariance of its correlations. No pointwise covariance assumption about OPE coefficients is needed.

In the free weight-four space, the independent signs leave just $F_{02}\cdot F_{12}$ and $F_{03}\cdot F_{13}$, and the exchange retains their sum. This is the free $01$ component up to sign. The unit and all lower channels are removed. By the measured frame's signed-axis equivariance this one-dimensional projector intertwines the physical and free spaces for all sufficiently small $\delta$. Choose the Ward action from that very equivariance clause. The physical $J^{\rm E}$ transforms by the required character and is nonzero by the axis pair. Thus $L_{\delta,4}^{-1}(\delta^4 J^{\rm E})=c_\delta J^{\rm free}$ exactly, with $c_\delta\to1$.

Change variables $y=\delta z$ in $D_\delta$. The factors $1/\delta$ and $\delta$ cancel and the volume gives $\delta^4$. The [separated physical OPE through weight four](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PhysicalOPE/SingleCluster.lean#L14-L27) on the two unscaled inputs leaves an error bounded by $O(\delta(1+|\log\delta|)^N)$ after the volume factor. Expressing the retained output with the factor $\delta^8$ of §3.1 leaves $\delta^{-4}$ outside the moving frame. The projected term $L_{\delta,4}(J^{\rm free})$ is exactly $\delta^4J^{\rm E}/c_\delta$. The remaining coefficient therefore converges to the projected free one. The bounds are uniform on the support of $\nabla\chi$, so this conclusion follows directly by bounding the difference of the physical integrand and its limiting expression. It does not require a separately chosen extension through the collision point.

To compute the surviving free coefficient, contract one stress leg with $F_{ij}(0)$ at the central insertion. Write its kernel as $K_{al}(z)$, suppressing color, and the uncontracted curvature at the other leg at zeroth Taylor order as a constant two-form $D_{al}$. Differentiating $1/(4\pi^2|z|^2)$ gives $\sum_a\partial_a K_{al}=\delta_{lj}\partial_i\delta_0-\delta_{li}\partial_j\delta_0$. The free stress with one contracted leg including both choices is

```math
S_{ab}=-\sum_l(K_{al}D_{bl}+D_{al}K_{bl})
+\tfrac12\delta_{ab}\sum_{k,l}K_{kl}D_{kl}.
```

It is traceless as a distribution. The Bianchi identity gives $\partial_aS_{ab}=-(\partial_a K_{al})D_{bl}$ with repeated indices summed. Thus the dilation flux $-\int(\partial_a\chi)z_b S_{ab}$ is $\partial_i(z_bD_{bj})(0)-\partial_j(z_bD_{bi})(0)=2D_{ij}$. There are two legs at the central quadratic field. The weight-four output is therefore four times that field. A complete contraction would supply only the killed unit. This proves (19).

The position $x$ and spectator separations are fixed during the small-shell limit. The argument makes no uniform assertion as the outer separation tends to infinity.

### 3.3. A strictly separated triple sampling formula

Choose two insertion points $x_\pm=\pm t e_0/2$. Set

```math
K_{ab}(y;t)=-\langle T_{ab}(y)J^{\rm E}(x_+)J^{\rm E}(x_-)\rangle
+\langle T_{ab}\rangle\langle J^{\rm E}(x_+)J^{\rm E}(x_-)\rangle ,
\qquad K_\Theta=\sum_a K_{aa}.
```

Use a smooth compact cutoff $\psi$ equal to one near the two points, and $\chi_{\delta,\pm}(y)=\chi((y-x_\pm)/\delta)$ with disjoint supports inside that region. Define

```math
\begin{aligned}
\mathcal A(t)&=\lim_{\delta\downarrow0}\int
(\psi-\chi_{\delta,+}-\chi_{\delta,-}) K_\Theta\,d^4y
+\sum_{a,b}\int(\partial_a\psi)y_b K_{ab}\,d^4y .
\end{aligned}
```

Then the result is independent of the indicated cutoffs, and

```math
\mathcal A(t)=-(t\partial_t+8)G(t)
=\frac{4A(t)-5B(t)+C(t)+30Y(t)-36G(t)}9 .
\tag{20}
```

Indeed conservation off the pair gives $\partial_a(y_b K_{ab})=K_\Theta$. After integration by parts only the two inner fluxes remain with opposite sign. Writing $y_b=(y-x_\pm)_b+(x_\pm)_b$ in each gives (19) for the first term and the exact translation flux for the second. The subtracted constant in $K$ has zero translation contribution and its local dilation integral is $O(\delta^4)$. Summing both derivatives of the insertion points gives $t\partial_t G(t)$. The second equality is (13). The smooth outer cutoff can be confined to a ball of radius $2t$. Its derivative term must be kept. Discarding it on grounds of local conservation would make (20) false.

This proves the spherical prescription for these contact coefficients using the named matching statements. In particular an improvement $\mathcal A(t)\ge c\,G(t)/\log(t/t_*)$ with $c>0$ eventually would give $t^8G(t)\to0$ by integration, hence a positive gap by §1 and the compact source argument. Positivity of the scalar trace *pair* only controls part of the measured right side of (20). It does not determine the sign of this connected triple.

## 4. Two genuinely different ways to imitate the proposed response

### 4.1. Complete cancellation of a strictly positive, correctly normalized trace

There is a degeneracy in (14) even at the level of complete positive two-point functions. On a massive shell let $x=|\mathbf p|^2/\sigma$ and drop the common factor $|\mathbf p|/(4\pi^2)$ from (10). The two columns below multiply $d\rho_0,d\rho_2$, respectively.

| Pair | Spin zero | Spin two |
|---|---|---|
| $A$ | $x^2/3$ | $2x^2/3$ |
| $G$ | $x(1+x)/9$ | $(5x+2x^2)/9$ |
| $B$ | $-x$ | $0$ |
| $C$ | $3$ | $0$ |
| $Y$ | $x^2/45$ | $1/2+x/3+2x^2/45$ |

For the last row, boost along the third axis. Multiply the spatial rest tensor on both sides by $\operatorname{diag}(1,1,\sqrt{1+x})$. The expected square of component $12$ after angular averaging is one tenth of the expected squared norm of the traceless part, since that space has dimension five and a normalized shear has two entries of modulus $1/\sqrt2$. Applying this to the scalar and traceless rest projectors gives the two entries shown.

It follows that the massive contributions to **both** $P$ and $S$ use just $d\nu=d\rho_0+2d\rho_2$. The respective kernels are
```math
\tfrac43 x^2+\tfrac52 x,\qquad 3-\tfrac43 x-\tfrac{16}{15}x^2.
\tag{21}
```
Equivalently $P=-\tfrac32 tA'-5A$ by (13), and $S$ is then fixed by (14). The positive anomaly can be moved between channels without changing this test, within the cone of positive spectral measures.

Here is a gapless model. Fix a mass unit $\mu>0$ and write $u=\sigma/\mu^2$. Use no null component and take
```math
\begin{aligned}
d\rho_0&=\frac{d_G}{48\pi^2}\sigma^2 b(u)\,d\sigma,\qquad
 b(u)=\mathbf1_{\{u\ge e\}}(\log u)^{-2},\\
d\rho_2&=\frac{d_G}{80\pi^2}\sigma^2\big(1-\tfrac56 b(u)\big)\,d\sigma .
\end{aligned}
\tag{22}
```
Set $b=0$ below its cutoff. Both measures are positive. These rest projectors give a Lorentz covariant conserved Gaussian tensor field on the symmetric Fock space of the one-particle measure. To see locality, write each projector in terms of $p_\mu p_\nu/\sigma-g_{\mu\nu}$, with $g$ the Minkowski metric of signature $(+---)$. The worst denominator $\sigma^2$ is canceled by the indicated density. The commutator is a superposition of derivatives of the scalar mass-shell commutators, which vanish at spacelike separation by Lorentz invariance and the equal-time data. The integrals define tempered distributions by polynomial growth. The one-particle measure has no zero-momentum atom, so the vacuum is simple. There is positive spectrum arbitrarily close to zero.

In (22), $d\nu=d_G\sigma^2d\sigma/(40\pi^2)$ exactly. Integrating (10) gives
```math
 A(t)=\frac{3d_G}{\pi^4 t^8},\qquad
 C(t)\sim\frac{3d_G}{\pi^4t^8\log^2(1/(\mu t))}
 \quad(t\downarrow0).
```
For the first integral put $v=\sigma/E^2$ and use $\int_0^1(1-v)^{5/2}dv=2/7$, followed by $\int_0^\infty E^7e^{-tE}dE=5040t^{-8}$. For the second, $L^2 b(\sigma/\mu^2)\to1/4$ at fixed $t^2\sigma>0$ for $L=\log(1/(\mu t))\to\infty$. On $t^2\sigma\ge e^{-L}$ this product is bounded by one. The excluded region contributes $O(L^2 e^{-3L})$ in the rescaled integral by the factor $(t^2\sigma)^2$. The integral in $v$ is $\int_0^1 v^2(1-v)^{1/2}dv=16/105$. These constants give the displayed normalization.

Thus $P(t)=21d_G/(\pi^4t^8)$, $S(t)=0$ and $Y(t)=G(t)-C(t)/12$ at **every** positive time. Since $G=(4A+B)/6$ and $-B\sim C/4$, all three leading stress coefficients agree with the Wilson ultraviolet comparison. The trace is strictly positive, and it is canceled exactly in (14).

One can even arrange $S(t)>0$ at every time, with $t^8P(t)\to0$ as $t\to\infty$. Keep $\rho_0$, replace $\nu$ by $(1-e^{-u})\nu$, and solve for $\rho_2$. It stays positive since $1-e^{-e}>5/6$. In the positive integral for $t^8P(t)$ using (21), change variables to $tE,t^2\sigma$. The sole remaining $t$ dependence is $1-\exp[-(t^2\sigma)/(\mu t)^2]$, strictly decreasing at fixed $t^2\sigma>0$. Differentiation under the integral gives the claim by (14). The spectrum remains gapless. These models fail the local stress charge test. Their commutators are scalar operators, so commuting an integral of this tensor with a field cannot implement its nonconstant spacetime derivative. This failure is precisely where the compact charge argument would rule out the second example.

### 4.2. Canonical translation charges and a finite Maxwell coefficient

A separate example has the true charge and a positive trace pair. Take $12d_G$ independent real scalars with the conformal improvement, one with mass $m_0>0$ and the rest massless. Use their total stress on their vacuum Fock space. Each time-zero improvement in the translation density is a spatial derivative, and the integrated rotation improvement reduces to spatial derivatives by symmetry. On a compact word the boundary terms vanish once their supports are spacelike to the word. The canonical translation and rotation commutators therefore hold. The total vacuum is simple and the massless factors are gapless.

For clarity, for one scalar the Euclidean density in the present convention is
```math
 T_{00}=-\tfrac12:(\partial_0\phi)^2:
       +\tfrac12:\!|\nabla\phi|^2\!:
       +\tfrac12m_0^2:\!\phi^2\!:
       -\tfrac16\nabla^2:\!\phi^2\!: .
```
Here the gradient is spatial and the mass is set to zero for a massless factor. Wick contracting $1/(4\pi^2|x|^2)$ gives $A(t)=1/(4\pi^4t^8)$ per massless scalar. In units of $1/(16\pi^4t^8)$, the terms in this calculation are $24$ for the two derivative squares together, $-40$ for their cross terms with the improvement, and $20$ for the improvement squared. The massive short-distance leading coefficient is the same by rescaling the scalar mass shell. The trace is $m_0^2:\!\phi^2\!:$ in the massive factor, up to the convention for its overall sign. Thus the total has the three Maxwell coefficients in §2.3. It lacks the logarithmic Wilson anomaly.

The massless factors have $S=0$. The massive factor has $P_m>0$ given by a positive Laplace measure supported on $[2m_0,\infty)$. Consequently for $t>4/m_0$,
```math
 S(t)=S_m(t)=\tfrac25(-tP_m'(t)-8P_m(t))
 \ \ge\ \tfrac25(2m_0 t-8)P_m(t)>0 .
```
This response is integrable in the relative measure of (17) at large times, because the massive term decays exponentially while the massless terms in the denominator decay as $t^{-8}$. The same conclusion holds for fixed $\lambda>1$ with $S_\lambda$ positive eventually, using $S_m(\lambda t)/S_m(t)\le 2\lambda e^{-2m_0(\lambda-1)t}$ at sufficiently large $t$ on its positive kernel. Strict improvement at each sufficiently large time and a finite Maxwell coefficient can therefore coexist with a vanishing physical gap. This product does introduce additional microscopic fields, and makes no claim to reproduce the Wilson OPE.

## 5. A restriction on the possible infrared theory

There is a stronger alternative to asking for a pointwise improvement of a fixed size. A weak integrated control of the *negative* part of an angular response, even without any positive lower bound on the trace at large distances, forces a conformal stress theory to appear along some sequence in the gapless case. The following argument includes higher stress correlations and charges. It does not classify such conformal theories.

**Theorem.** Work in one named phase of §§1–3. Suppose for some $t_0>0$ and $\epsilon>0$ that
```math
 \int_{t_0}^\infty t^7 [\,\epsilon C(t)-S(t)\,]_+\,dt<\infty .
\tag{23}
```
In particular the eventual inequality $Y-G\ge-(1-\epsilon)C/12$ would be sufficient. Put $F_*(t)=t^8 P(t)$, $Z=21d_G/\pi^4$. Exactly one of the following holds.

1. $F_*(t)\to0$ and the physical Hamiltonian has a strictly positive gap.
2. The phase is gapless. Then $F_*(t)\to L$ with $L\ge 9\eta/W^2>0$ and
```math
 t^8(A,G,Y,B,C)(t)\longrightarrow
 (L/7,\ 2L/21,\ 2L/21,\ 0,\ 0).
\tag{24}
```
There is a sequence $R_n\to\infty$ along which **all** the Wightman functions of the scaled centered stress
```math
 \mathcal T_{R,\mu\nu}(x)
 =R^4\big(T^{\rm M}_{\mu\nu}(Rx)-\langle T^{\rm M}_{\mu\nu}\rangle\mathbf1\big)
\tag{25}
```
converge as tempered distributions. The vacuum theory generated by this limiting stress has positive metric, simple vacuum, relativistic spectrum, a nonzero traceless conserved stress, and the local Poincaré charges. It obeys the infinitesimal conformal Ward identities of a stress tensor of dimension four on all stress words, as proved in §6. The limit is taken in the stress-generated theory. There is no assertion about a limit of the other fields, asymptotic completeness or an extension to a global conformal group on compactified spacetime.

The hypothesis (23) is open here for the Wilson theory. A separate obstruction would be required to exclude branch 2. The product in §4.2 admits that branch with a nonzero massive trace at every finite scale. In particular a traceless stress in the scaling limit can coexist with a nonzero trace in the original theory.

### 5.1. The endpoint and the trace integral

By (14) the total upward variation of $F_*$ on $[t_0,\infty)$ is finite under (23). Since $F_*$ is nonnegative, its downward variation is also finite, and $L\ge0$ exists. Thus
```math
 \int_{t_0}^\infty t^7(|S|+C)(t)\,dt<\infty .
```
Indeed $\epsilon C\le S+[\epsilon C-S]_+$. The trace integral over $(0,t_0)$ is finite by the matched anomaly. Because $C$ is decreasing, its integral on $[t/2,t]$ with this weight controls $t^8 C(t)$, which therefore tends to zero at infinity. Equation (15) gives $t^8B(t)\to0$. A useful independent expression, with the normalization in (10), is
```math
 \int_0^\infty t^7 C(t)\,dt
 =\frac{96}{\pi^2}\int_{(0,\infty)}\sigma^{-3}\,d\rho_\Theta(\sigma),
 \qquad \rho_\Theta=3\rho_0.
\tag{26}
```
Integrate the positive kernel in $t$ and substitute $\sqrt{\sigma}/E$ in the energy integral. The remaining factor is $5040\int_0^1 v^5\sqrt{1-v^2}\,dv/(4\pi^2)=96/\pi^2$.

The identity $P=-\tfrac32tA'-5A$ yields
```math
 A(t)=\tfrac23 t^{-10/3}\int_t^\infty u^{7/3}P(u)\,du .
```
There is no homogeneous term by (11)–(12). Hence $t^8 A(t)\to L/7$. The definition of $P$ gives the claimed limit for $G$. To control $Y$, note that $P$ has positive Laplace measure and $F_*$ is bounded on the whole positive axis. For any fixed $k$, $t^{8+k}|P^{(k)}(t)|\le c_k t^8 P(t/2)$, by bounding $(tE)^ke^{-tE/2}$. The second derivative of $F_*$ with respect to $\log t$ is bounded. Its first derivative tends to zero by convergence of $F_*$ and uniform continuity of that derivative. Thus $t^8 S(t)\to0$, giving the remaining limit in (24).

A vanishing $L$ implies a gap by the compact test and (11). A positive gap implies vanishing $L$ by spectral damping. In the gapless case $Q(\ell)\ge\eta$ at every length. Apply the triangle bound of §2.4 and $9G\le P$, then take $\ell\to\infty$ under the summable weights. This gives $L\ge9\eta/W^2$. If $Y\ge G$ at every separation, (14) and (26) even force
```math
 \int \sigma^{-3}\,d\rho_\Theta
 \ \le\ \frac{\pi^2}{240}(Z-L).
```
The deficit term $L$ therefore cannot approach zero through positive values in a gapless family satisfying the hypotheses.

### 5.2. Compactness of all the stress words

For each real component $X$ of the centered Minkowski stress, including its trace, write
```math
 V_X(s)=\|P_s X(0)\Omega\|,\qquad M_X(s)=\|P_s X(0)P_s\|.
```
All diagonal pairs of the continued Hermitian components are bounded by a constant times $t^{-8}$, by (24), the ultraviolet bounds and the tensor decompositions in §2. The same holds on compact intervening intervals by continuity. On $E<s$, $e^{-E/s}\ge e^{-1}$. Thus $V_X(s)\le C s^4$ at **all** energies and $V_\Theta(s)=o(s^4)$ as $s\downarrow0$ for the centered trace. The [rare-event argument, Lemma 4](distant.md#3-paying-for-rare-configurations) applies to one Hermitian component at a time. Its proof uses the compression bound, localization of its polar projections and positive energy, with no rotation law or zero vacuum expectation required for that step. Apply it in units of energy $s$. It gives
```math
 M_X(s)\le K\sup_{x\ge1}\exp[-(\log x)^{3/2}/2] V_X(xs).
```
Consequently $M_X(s)\le C' s^4$ and $s^{-4}M_\Theta(s)\to0$ at low energy, by cutting off the uniformly small tail in $x$. All these statements concern an entire Hilbert-space compression. A two-point estimate alone would bound only the vacuum column.

For (25), the translated generator is $H_R=RH$ and the point norm up to energy $s$ in these units is at most $R^4M_X(s/R)\le C's^4$. Equations (3)–(4) apply with $p_v=4$ and constants independent of $R$ in these units. In particular for every fixed word of $k$ compactly or Schwartz smeared scaled fields its smooth-energy vacuum norms of all fixed orders are bounded uniformly by products of fixed Schwartz seminorms of the tests. These bounds give equicontinuity on the joint Schwartz space. For example expand a joint test in tensor Hermite functions. The individual seminorms grow at most polynomially in the Hermite indices by the creation and annihilation identities, and the coefficients of a Schwartz function decrease faster than every polynomial by repeated integration by parts with the harmonic oscillator. The sum is absolutely controlled by a fixed joint seminorm.

Select subsequences by a countable dense set of joint tests for each word length. Any such distributional limit is positive, Poincaré covariant, local and satisfies the spectrum condition, since the corresponding quadratic inequalities, test identities and Fourier support conditions pass to the limit. Use the positive word form modulo its null space and completion to obtain the stress Hilbert space. Adjointness makes the null space a left ideal by Cauchy–Schwarz. The continuous Poincaré representation is induced by covariance on the total words. Local translation and Lorentz commutator identities on stress words pass by the same test identities, since the original charges have the correct powers under (25), and a scalar vacuum subtraction commutes with all fields. The mean tensor is Lorentz invariant. The identities as vectors follow by pairing with every word. This argument uses no limit of unidentified operator products at coincident points.

In every such limit the trace vanishes on all words. First restrict the two inputs adjoining a trace insertion to bounded energy. Its point compression tends to zero by the improved $M_\Theta$ bound. For the omitted tails, use the uniform smooth-energy bounds on the words on both sides and (4), making the error arbitrarily small uniformly in $R$. The limits of the reflected pairs in (24) are genuinely present in the Wightman theory. For instance the scaled spectral measures of $J$ have mass at most $Cs^8$ below $s$, so Fourier convergence on Schwartz tests also determines their integrals against $e^{-tE}$ by smooth exhaustion of the cone. The limit at the axis is $(2L/21)t^{-8}$, proving nontriviality in branch 2.

**Vacuum multiplicity in these limits.** There is a short passivity estimate stronger for this purpose than a norm bound on bounded local contractions. For a Hermitian compact word polynomial $X_R$ in the scaled fields with a fixed containing double cone, let $\xi_R=(X_R-\langle X_R\rangle)\Omega$. Then
```math
 \|\mathbf1_{[0,s)}(H_R)\xi_R\|\le C_X s\qquad(0<s<1),
\tag{27}
```
uniformly in $R$. Take a real spatial probability $q$ of small compact support with $|\widehat q|\ge1/2$ on the unit ball and average spatial translates with $q_s(y)=s^3 q(sy)$. Denote the resulting word integral by $A_s$. On the smooth-energy vacuum domain,
```math
 2\langle A_s\Omega,H_R A_s\Omega\rangle
 =\langle\Omega,[A_s,[H_R,A_s]]\Omega\rangle .
```
The two translated words in the integral on the right, one differentiated, commute when their displacement exceeds the fixed causal diameter. Their vacuum products are uniformly bounded by the smooth-energy estimates. Integrating over the displacement using $\|q_s\|_2^2$ bounds the right side by $C s^3$. On $s/2\le E<s$ the momentum multiplier is at least $1/2$ in modulus by the cone, so the spectral mass of $\xi_R$ on this band is at most $C's^2$. Sum the geometric series and use simplicity of the original vacuum to exclude an atom of the centered vector at zero. General compact words follow by taking Hermitian parts.

The spectral estimates pass to the limit by testing continuous cutoff functions of energy through vacuum products of translated words. For smooth compact energy cutoffs the inverse Fourier integrals against translated correlations are justified by the uniform norm bounds, and smooth majorants suffice for (27) with an enlarged constant. Thus every limit has no invariant vector orthogonal to the vacuum, by totality of compact words. This argument applies to ordinary subsequential limits. An average over scales could retain extra invariant vectors from fluctuations of the means, which is why the averaging step below is followed by a separate choice of scales.

## 6. From infrared compactness to conformal stress identities

Here are details of the last assertion of the theorem. The arguments apply in four spacetime dimensions. They use a logarithmic average twice, for different purposes. First it selects genuine dilation-invariant subsequential limits. Then it tests whether a quadratic charge could have a residual vacuum action in one such limit. Throughout this section $T$ denotes the centered **Minkowski** stress in the relevant limiting theory. Greek indices are raised with $g$. A conformal current is used only where the stress is traceless.

### 6.1. Spin and dilation in a positive Hilbert space

Suppose a finite family of local fields transforms as a finite-dimensional Lorentz multiplet and under unitary dilations by $D_b X(x)D_b^{-1}=b^d X(bx)$, with invariant vacuum. The following observation also holds for a finite multiplet of generalized vectors $v=X(0)\Omega$ with the same transformations. A generalized vector here is a compatible family of vectors on bounded energy intervals, of at most polynomial norm growth. Then
```math
 \|P_s v\|\le C s^d,\qquad
 \text{positive-mass spin }j\text{ in }v
 \quad\Longrightarrow\quad d>j+1 .
\tag{28}
```

For a tempered covariant field on the vacuum, the generalized vector exists. Local distributional continuity of the vacuum vector already gives temperateness by translation covariance. Indeed a smooth partition into translates of a fixed compact box has bounded overlap, the vacuum seminorm bounds on all translates are identical by unitarity, and summing the translated estimates costs only a Schwartz weight of power greater than four. On each bounded energy cut choose a test whose Fourier transform is one on the cut of the forward cone. Translation covariance and convolution identify its vacuum vector there with the point vector. More explicitly, convolution of the field test by another test multiplies its vacuum vector by the latter Fourier transform in joint momentum, so comparing the two orders of convolution proves compatibility. Polynomial bounds follow by dilating a Schwartz cutoff. Since $D_b H D_b^{-1}=bH$ and $D_b v=b^d v$, scaling gives the first inequality and exact scaling of squared norms. In particular there is no zero-momentum atom when $d>0$, even if the invariant subspace is larger than one-dimensional.

For the second assertion disintegrate the matrix spectral measure as in §2.1. On a compact mass band $m\le\sqrt\sigma\le2m$, a nonzero rest spin $j$ gives at least $c_m s^{2j+2}$ in the squared norm summed over the components for all sufficiently large $s$. To verify this lower bound decompose the finite Lorentz representation, or its dual as appropriate for the matrix density, into irreducibles $(a,b)$ of the double cover. In these coordinates the representation is a tensor product of symmetric powers of two-dimensional spinors of degrees $2a,2b$. This is the usual finite-dimensional decomposition obtained from the two commuting $\mathfrak{sl}_2$ factors of the complexified Lorentz algebra. In a rotation-invariant product norm, a boost of rapidity $u$ has weights $e^{u(m_1-m_2)}$ on the two spin weight bases. An inverse boost just reverses the axis. The highest boost vector has nonzero projection on every rotation spin $j=a+b-k$, $0\le k\le 2\min(a,b)$. Indeed the rotation highest vector in polynomial coordinates is
```math
 (z_1w_2-z_2w_1)^k z_1^{2a-k}w_1^{2b-k}.
```
Applying the simultaneous lowering operator $2b-k$ times gives a nonzero coefficient of $z_1^{2a}w_2^{2b}$. These spins exhaust the product by dimension. The positive rest matrix commutes with rotations, so in a diagonal irreducible block carrying the indicated spin it has a positive multiple of the corresponding spin projector. At least one such diagonal block is nonzero by positivity. The boosted trace is bounded below by this weight times a positive constant times $e^{2(a+b)u}\ge e^{2ju}$. On $s/2<E<s$ the boost factor $e^u$ is bounded below by $s/(4m)$ for large $s$, and shell volume is bounded below by a constant times $s^2$. This proves the estimate after integration on a band of nonzero weight.

If $d<j+1$ this growth already contradicts the first part of (28). At equality, use the disjoint smaller mass bands obtained by factors $4^{-k}$. Covariance under dilations multiplies squared mass-band readings by the factor $4^{-2dk}$ while replacing $s$ by $4^k s$. Thus each of infinitely many bands contributes at least the same $c_m s^{2d}$ for fixed sufficiently large $s$, again impossible. This strict endpoint will be used for dimensions one and three.

For a conserved symmetric traceless rank-two multiplet of dimension four and zero mean, only positive-mass spin two can occur. The rest tensor is spatial traceless. On the punctured null orbit the only possible polarization is $pp$ as in §2.1. That orbit would contribute a positive multiple of $s^6$ to the squared energy-cut norm since its measure has degree two. This is incompatible with $O(s^8)$ at small $s$. In particular every multiplet of dimension at most three has zero mixed two-point function with this stress. On the massive orbit the two rest spaces share no spin by (28), and elsewhere the stress has no weight.

### 6.2. Local conformal currents and an average over radii

For a polynomial conformal Killing vector $\xi$, let $\delta_\xi X=i[Q_\xi,X]$ for a compact word $X$. Here $Q_\xi$ is the compactly cut off integral of $T_{0\nu}\xi^\nu$ with real smooth time profile of mass one, using a spatial cutoff equal to one on a neighborhood of the causal shadow of $X$ for those times. The current is conserved by symmetry, conservation and tracelessness. Its commutator with $X$ is independent of these choices. Indeed it vanishes outside the causal set of the compact support by locality. The difference of two time-profile one-forms is the differential of the difference of their primitives chosen to rise from zero to one. On that causal set this difference vanishes at large past and future times. Hence a compact cutoff can be put on the primitive difference and the divergence identity proves independence. The same argument works between two proper time-oriented inertial frames. Their times both tend uniformly to the corresponding infinities in the unbounded past and future parts of the causal set. This also proves Lorentz covariance of the commutators with the transformed vector fields.

Write
```math
 D(y)=y,\quad
 \kappa_a(y)=2(a\cdot y)y-y^2a,\qquad
 D^x(y)=D(y-x),\quad \kappa_a^x(y)=\kappa_a(y-x).
```
The vector $a$ is constant. Define two local operator distributions
```math
 Z_{\mu\nu}(x)=\delta_{D^x} T_{\mu\nu}(x)-4T_{\mu\nu}(x),
 \qquad
 U_{a,\mu\nu}(x)=\delta_{\kappa_a^x} T_{\mu\nu}(x).
\tag{29}
```
Here $U_a$ has no relation to the unitary of §1. In smeared expressions expand the polynomial in $x$, and use fixed charge cutoffs on a neighborhood of the support. This involves only finite sums of compact word products and gives distributions by the energy estimates. They are local even relative to other such fields. For each sufficiently small support one can take very short time averaging and cut off the spatial integral in a slightly larger double cone. A partition of unity handles arbitrary compact spacelike separated supports. Translation and Lorentz covariance follow from the current construction. When dilations are available as an external symmetry of the stress, $Z$ and $U_a$ have dimensions four and three respectively. Indeed a charge with a homogeneous polynomial of degree $q$ transforms with factor $b^{1-q}$ under $D_b$ when the averaging region is enlarged by $b$.

The Poincaré commutator laws give
```math
 \delta_D T=x\cdot\partial T+4T+Z,\qquad
 \delta_{\kappa_a}T_{\mu\nu}
 =\mathcal K_a T_{\mu\nu}+2(a\cdot x)Z_{\mu\nu}+U_{a,\mu\nu},
\tag{30}
```
where
```math
 \mathcal K_a T_{\mu\nu}
 =\kappa_a\cdot\partial T_{\mu\nu}
   +8(a\cdot x)T_{\mu\nu}
   +\omega^\rho{}_\mu T_{\rho\nu}+\omega^\rho{}_\nu T_{\mu\rho},
 \qquad \omega^\rho{}_\mu=2(a_\mu x^\rho-x_\mu a^\rho).
```
Indeed the constant and infinitesimal Lorentz parts in the Taylor expansion of the vector field about $x$ are the known charges. The remaining linear part is dilation about $x$. Taking divergences gives
```math
 \partial^\mu Z_{\mu\nu}=0,\qquad
 \partial^\mu U_{a,\mu\nu}=-2 a^\mu Z_{\mu\nu}.
\tag{31}
```
In the second computation the derivative terms from the Lorentz part cancel the corresponding orbital terms. The derivatives of the two spin terms give $-6a^\rho T_{\rho\nu}$ and $-2a^\rho T_{\nu\rho}$, using zero trace. These cancel the derivative of $8(a\cdot x)T_{\mu\nu}$. The tensor $Z$ also inherits symmetry and tracelessness.

Begin with any ordinary subsequential stress limit of §5.2. Take the logarithmic averages of its scaled Wightman distributions over $1\le R\le e^N$, with measure $dR/(NR)$. Scaling the first limit again at any fixed radius is itself an ordinary limit of the original fields. Thus the common distribution bounds of §5.2 hold for the entire orbit. Limits of the averages exist along subsequences, by the same compactness argument, and they preserve positivity, covariance, locality, conservation, tracelessness and the Poincaré commutator identities. The last identities hold with compact charge insertions and against arbitrary words, hence are linear identities of distributions. The stress is centered, and its two-point function on the time axis is unchanged by the scaling by (24). Translating the logarithmic integration interval changes the average on a fixed test by $O(1/N)$. Each average limit therefore has an external unitary dilation symmetry, obtained by the distributional covariance on words.

In this average limit, (28) says that $Z$ on the vacuum can have only massive spin two, while $U_a$ cannot have any massive spin two. At rest taking a divergence contracts a momentum invariant under spatial rotations, so it cannot create an absent rotation spin in the whole multiplet with index $a$ included. Thus (31) implies
```math
 Z(f)\Omega=0\quad\text{for every tensor test }f
\tag{32}
```
in the average theory. No assumption about its vacuum multiplicity has entered.

For a compact $f$ the quantity $\|Z(f)\Omega\|^2$ is an expectation of a fixed finite sum of stress words with chosen cutoffs. Its average is the average of nonnegative numbers in the individual scaled theories. Using a countable dense set of compact tests on increasing compact regions, select scales tending to infinity for which (32) holds in the limit for all the tests. Concretely the average of the sum of the first $k$ norms squared tends to zero along the chosen averaging subsequence. There must be a log radius exceeding $k$ where this sum is at most $1/k$ for sufficiently large averaging endpoints. Pass to an ordinary subsequential limit there and use continuity. This second limit is again an ordinary subsequential limit of the original fields by diagonal approximation on joint tests. In particular its vacuum is simple by (27).

On that Hilbert space (32) forces $Z$ to vanish on the entire word domain. A compact smear is closable, having a formal adjoint on the same domain. It commutes with fields in a nonempty open spacelike separated region. Words there applied to the vacuum are dense. To recall the density argument, orthogonality to those words gives vanishing of each ordered vacuum-to-vector boundary distribution on a product of open sets. The positive-energy tube in the successive translation increments and uniqueness of analytic continuation from that edge force vanishing for every test, hence orthogonality to all words. This is the usual Reeh–Schlieder argument. It uses the ordinary distributional edge-of-the-wedge theorem, also used below, in the two-wedge case of [Bros, Glaser and Epstein, Theorem 3, pp. 22–23](https://cds.cern.ch/record/875628/files/CM-P00058923.pdf#page=23). A closed graph containing zero action on a dense set contains zero action everywhere. Thus the first identity in (30) is the canonical dilation action on every smeared stress.

This selected theory has genuine dilation covariance. To check vacuum invariance, take the charge $Q_{D,R}$ with time scale and spatial radius both proportional to $R$ and spatial plateau large enough for every fixed word when $R$ is large. Its commutator on that word is independent of $R$. On the vacuum $Q_{D,R}\Omega$ stays norm bounded and converges weakly to zero. Indeed its stress smearing has Fourier size at most $c_n R^4(1+R E)^{-n}$ on the cone for each $n$, and the mass below $s$ of each stress vacuum measure is bounded by $C s^8$ by (24) and §5.2. Thus its norm outside each fixed small energy interval tends to zero, and its vacuum component is zero. Simplicity then gives weak convergence. Taking the vacuum commutator yields the homogeneous dilation Ward identity on every compact word. Integrating this differential identity on scaled tests gives invariance of all Wightman distributions under scaling with weight four per stress. This constructs the external unitaries $D_b$ in the selected theory itself.

### 6.3. Quadratic charges and the vacuum

A larger cutoff for $\kappa_a$ costs one extra power of $R$. Weak convergence as used for dilation does not follow. The following argument eliminates a residual vacuum functional by combining (27), analyticity in boosts and the endpoint in (28).

Let $X$ be any Hermitian compact stress polynomial with its vacuum expectation removed, in the dilation-invariant selected theory. Let $Q_1$ be a fixed real cut-off charge for $\kappa_a$, time profile and spatial plateau chosen to accommodate words in a small neighborhood of zero. Its dilated version is $Q_R=R D_R Q_1 D_R^{-1}$. With $X_R=R D_R^{-1} X D_R$, we have
```math
 \omega(i[Q_R,X])=\omega(i[Q_1,X_R]),\qquad
 \|P_s X_R\Omega\|\le C_X s\quad(s>0).
\tag{33}
```
The second assertion follows from (27) at energy $s/R$, using the trivial norm bound above one. The left side is constant for all sufficiently large $R$. The compact support of $X_R$ shrinks to the origin. Take logarithmic averages of $X_R\Omega$ over $1\le R\le e^N$ and extract a weak limit $v$ in the norm weighted by $(1+H)^{-2}$. This means ordinary weak convergence after application of that bounded weight, and gives a generalized vector with $\|P_s v\|\le C_Xs$. Changing the integration interval by a fixed log shift proves $D_b v=bv$. Pairings with the smooth-energy vector $Q_1\Omega$ pass to the limit. Smooth energy here also follows by time differentiation of its smeared vacuum two-point function.

Let $\mathcal K$ be the closed one-stress subspace spanned by $T(f)\Omega$. It is invariant under all Poincaré transformations and dilations. I show that the projection of $v$ there vanishes. The issue is that $X$ can have arbitrary compact support and need not have any finite-dimensional Lorentz law. Consider the tensor distribution
```math
 h_{\mu\nu}(x)=\langle T_{\mu\nu}(x)\Omega,v\rangle .
```
Its two boundary orderings, $h$ and the complex conjugate on real coordinates, coincide on the spacelike region by locality of $X_R$ for large $R$. The contribution of any bounded initial log interval disappears in the average. The two functions are holomorphic in opposite forward and backward tubes, using the spectral theorem for $T(0)\Omega$ and $v$. For an imaginary part $y$ in either tube their modulus is bounded by
```math
 c\big(|y^0|-|\mathbf y|\big)^{-5}.
\tag{34}
```
In fact on a band of energies of order $s$ the absolute spectral pairing costs at most $Cs^4\cdot C_X s$ by Cauchy–Schwarz. Sum dyadically with exponential damping. The distributional edge-of-the-wedge theorem gives an analytic continuation across every spacelike point. The real restriction is homogeneous of degree $-5$.

Fix any proper orthochronous Lorentz transformation $\Lambda$. Evaluate each component on the complex curve
```math
 z(\theta)=\Lambda(\sinh\theta,\cosh\theta,0,0).
```
For $0<\operatorname{Im}\theta<\pi$ the imaginary part is future timelike, and for $\pi<\operatorname{Im}\theta<2\pi$ it is past timelike. At the edges the two continuations meet at spacelike points. The glued function is entire and $2\pi i$-periodic. By (34) it is bounded off the edges by
```math
 C_\Lambda e^{5|\operatorname{Re}\theta|}|\sin(\operatorname{Im}\theta)|^{-5}.
```
Indeed the time minus spatial size of a future unit vector on the untransformed curve is $e^{-|\operatorname{Re}\theta|}$ before the sine factor. A fixed Lorentz transformation lowers this by at most a constant factor. Apply the disc submean inequality to the modulus raised to any exponent $0<q<1/5$ on discs of radius one. The singular factor is then uniformly integrable on the discs. Thus the entire function is bounded everywhere by $C'_\Lambda e^{5|\operatorname{Re}\theta|}$. Cauchy bounds on the punctured plane in $e^\theta$ show it is a Laurent polynomial with exponents from $-5$ to $5$.

There is a finite-dimensional consequence. On the connected real unit spacelike hyperboloid the restriction of any such analytic component to every unit timelike geodesic is a combination of the eleven exponentials just found. At a single base point its derivatives through order ten determine it along all these geodesics by the Vandermonde determinant. In particular a vanishing jet forces vanishing on the open set swept out by the geodesics from that point and hence everywhere by analyticity. Homogeneity fixes the remaining radius. This proves that the space of such restrictions is finite dimensional. Uniqueness of analytic continuation makes restriction to that spacelike region injective on the tube functions, including their boundary values.

All Lorentz transforms of $v$ give tensor functions in this same finite-dimensional space. The map from their projections on $\mathcal K$ to these distributions is injective. Indeed zero pairing with all stress vacuum smears remains zero after inserting any smooth compact momentum cutoff, realized by convolution on the stress tests. The cut-off vector is then orthogonal to the dense spanning set of $\mathcal K$ and is zero. It follows that the projected generalized vector has a **finite-dimensional Lorentz orbit span**. The action there is continuous, as can be tested by finitely many pairings with stress smears. Its dimension under dilations is one, and all its components obey the first bound of (28) with $d=1$. A fixed boost changes the energy cut by at most a constant factor on the cone. By (28) this span has no positive-mass spectral weight at all. The one-stress space has only positive-mass weight, with no null shell and no vacuum component by §6.1. Hence the projection of $v$ is zero.

Since $Q_1\Omega\in\mathcal K$, (33) now gives
```math
 \omega(\delta_{\kappa_a}X)=0
\tag{35}
```
for every compact word by linearity. This argument rules out a residual vacuum commutator without assuming the quadratic charge itself converges as an operator.

### 6.4. The transformation of the stress

In the selected theory $U_a$ in (29) has dimension three by external dilation covariance. Thus $\langle T U_a\rangle=0$ as a Wightman distribution by (28). The centered conformal variation
```math
 B_{a,b}(x)=\delta_{\kappa_a^x} U_b(x)
```
is another finite Lorentz multiplet, now of dimension two. It is defined by the same compact-cutoff commutator procedure. Its mixed two-point function with $T$ also vanishes. The difference between $\delta_{\kappa_a}U_b$ and $B_{a,b}$ consists only of polynomials in $x$ times the local translation, Lorentz and dilation actions on $U_b$. They are the ordinary derivatives and finite-dimensional index and weight terms. Indeed those three actions agree with the geometric ones on every compact stress word by (30) with $Z=0$, the Poincaré identities and the product rule. Applying them to the compact product formula for a smear of $U_b$ differentiates its geometric transformation law. Consequently $\langle T\,\delta_{\kappa_a}U_b\rangle=0$ as well.

Use (35) on the two smears $T(f)U_b(g)$. These are finite combinations of compact stress words with a common containing region. Equation (30) and the mixed vanishing just proved give
```math
 \langle U_a(f)U_b(g)\rangle=0 .
```
Taking real components and adjoint tests proves zero vacuum action of $U_a$, hence zero action on the word domain by the same locality and density argument as for (32). Therefore the exact stress variations are $4T+x\cdot\partial T$ and $\mathcal K_a T$. Their vacuum Ward identities hold on every compact word, and then on Schwartz tests by continuity. This completes the theorem.

## 7. What can be said without the sign hypothesis

The step from a traceless compactness limit to conformal stress identities used only the endpoint bounds of §5.2 and the existence of one nonzero traceless stress tangent with the uniform estimates there. This gives a useful restriction even when (23) fails. In this section a tangent means a distributional limit along an increasing sequence of physical lengths. A zero charge action refers to local commutators in that limit, not to the absence of time translations on its Hilbert space.

### 7.1. A positive lower bound or a conformal tangent when the stress is bounded

Suppose $\sup_{t>0}F_*(t)=M<\infty$. This is equivalent to boundedness of $t^8G(t)$ by (11). The other stress components are then also bounded in the same units **without** (23). In fact on spectral energies $E>0$ the density of each squared component is at most $c\,g(2E)$, with $g$ as in (10), including the null contribution. For the massive terms this follows from the table in §4.1. At doubled energy the shell radius is at least $\sqrt3 E$ on $\sigma\le E^2$, and $4E^2/\sigma-1\ge 3(1+x)$. The mixed polarization there dominates the shell radius times $1+x^2$ in both columns, which bounds every original component. The null weight scales as $E^5$. Thus every diagonal pair is bounded by a constant times $G(t/2)$. The estimates of §5.2 hold, including (27).

If the theory is gapless, the compact source bound implies
```math
 \inf_{t>0}F_*(t)>0.
\tag{36}
```
For a proof, suppose $F_*(R_j)\to0$. For any fixed $a\in(0,1)$, use log convexity of the positive Laplace transform $G$ between $aR_j/2$ and $R_j$. The first value times $R_j^8$ is bounded, the second tends to zero in these units, so $(aR_j)^8G(aR_j)\to0$. The same follows by monotonicity for any fixed $a\ge1$. Summable domination in the triangle bound of §2.4 would give $Q(R_j)\to0$, a contradiction.

Still in the bounded, gapless case, suppose $\liminf_{t\to\infty} t^8 C(t)=0$ and select $R_j\to\infty$ realizing it. The same interpolation shows $R_j^8 C(aR_j)\to0$ for every fixed $a>0$. Consequently §5.2 gives a subsequential traceless stress limit. For the compression improvement along the subsequence use (6) of the compact test at $s/R_j$, with the uniformly bounded high-$x$ tail, and $V_\Theta(xs/R_j)=o(R_j^{-4})$ for every fixed $x,s$. All fixed rescalings and further subsequential limits of this tangent inherit uniform bounds including (36). Their time-axis pair need not already be homogeneous. The averaging and selection in §6 work unchanged, since these common lower bounds keep the two-point function nonzero and the upper bounds give the weak dilation-charge estimate. They produce an ordinary subsequential limit with the conformal Ward identities. Its spectral and dilation laws give (24) along that subsequence, with some positive normalization. For example $t^8A$ is constant in that limit by dilation covariance, $B=C=0$ and (13) fixes $G,Y$ in terms of $A$.

Thus, in the bounded case, a gapless phase **without** such a conformal stress limit must satisfy $t^8C(t)\ge c>0$ for all sufficiently large $t$. It must also have a persistent shear deficit. For all $R$ in that range and $b>0$,
```math
 \frac1b\int_R^{e^bR} t^8(G-Y)(t)\,\frac{dt}{t}
 \ \ge\ \frac{c}{12}-\frac{M}{30 b}.
\tag{37}
```
This is the integral of (14). The estimate can force strict separation of the two orientations on some scales, but its sign can precisely offset the trace contribution. The low-energy scalar continuum of a non-improved massless scalar provides a check on this alternative. For example in four dimensions the minimally coupled massless stress has $\Theta$ proportional to $\Box:\!\phi^2\!:$, hence $C$ is a strictly positive multiple of $t^{-8}$, while all stress pairs are exactly homogeneous. Identity (14) then gives $G-Y=C/12$.

### 7.2. If the normalized stress grows without bound

If $F_*$ is unbounded, choose record lengths $R_j\to\infty$ with $F_*(R_j)=\sup_{t\le R_j}F_*(t)\to\infty$. Continuity and the finite ultraviolet limit permit this choice. Consider
```math
 \mathcal S_j(x)=F_*(R_j)^{-1/2}\mathcal T_{R_j}(x).
```
For $0<t\le1$, the rescaled pair $R_j^8 G(tR_j)/F_*(R_j)$ is bounded above by $t^{-8}/9$, while for $t\ge1$ it is bounded by $t^{-6}/9$ by (12). At $t=1$ it is at least $2/45$. By the doubled energy comparison in §7.1, all squared components satisfy the same type of upper bound with a constant. On a cut below energy $s$ these bounds imply $V(s)\le C(s^3+s^4)$ and hence $M(s)\le C'(s^3+s^4)$ by Lemma 4 of the compact test. As before we get ordinary subsequential limits of all the Wightman distributions, simple vacuum by (27), and a nonzero conserved local tensor.

Its local translation and Lorentz charge actions on its own words are **zero**. To see the normalization, write $c_j=F_*(R_j)^{-1/2}$. In the scaled theory with stress $\mathcal T_{R_j}$, the commutator of the charge of $\mathcal S_j$ with any $\mathcal S_j$ word is $c_j$ times the geometric variation of that word. The latter has fixed distributional bounds. Send $j\to\infty$. This leaves Poincaré covariance under the limiting representation intact. It prevents mistaking a tensor surviving an extra normalization for the original charge-generating stress of that limiting theory.

### 7.3. An exact endpoint for the fastest allowed growth

The maximal possible growth in this last alternative is $F_*(t)=O(t^2)$ by (11)–(12). There is a sharp structural description if the coefficient of $t^2$ survives. With a fixed positive mass unit for comparing powers, write $\gamma=\lim_{t\to\infty} t^6G(t)$. This limit always exists by (12).
```math
 \gamma>0
 \quad\Longleftrightarrow\quad
 T\Omega\text{ has a nonzero punctured-null component}.
\tag{38}
```
Indeed the massive contribution to $g(E)/E^5$ is bounded above by a constant times $\int_{(0,E^2)}\sigma^{-2} (d\rho_0+d\rho_2)$, which tends to zero. This measure is locally finite down to zero because the same kernels at any strictly larger fixed energy bound it from below up to a positive constant. The null contribution to $g(E)/E^5$ is constant. Substituting $tE$ in the Laplace integral proves (38), using a fixed smaller positive time to dominate the integrand by monotonicity of $g(E)/E^5$. The same argument for the full matrix, or the doubled energy comparison restricted to the massive part, gives
```math
 t^6(A,G,Y,B,C)(t)\longrightarrow (3\gamma,\gamma,\gamma/5,0,0).
```

If $\gamma>0$, the theories generated by $R^3(T^{\rm M}(Rx)-\langle T^{\rm M}\rangle)$ have a unique limit as $R\to\infty$, with **all** vacuum distributions those of a multiple of the Hessian of a free massless scalar. Here is a proof. For $R\ge1$ the same compactness estimates as in §7.2 hold, using $G(t)\le C(t^{-6}+t^{-8})$, and give simple vacuum in every limit. The spectral measures on bounded windows converge to the null component alone since the massive contribution goes to zero in their diagonal Laplace transforms. The null contribution is invariant under scaling with weight three. Covariance gives the full limiting matrix $c\,p_\mu p_\nu p_\rho p_\sigma$ on the forward massless shell with $c>0$. This is exactly the covariance of $\sqrt c\,\partial_\mu\partial_\nu\phi$. Every limiting tensor component $X$ satisfies $\Box X=0$ on the vacuum by this measure and thus on all words by locality and density.

For completeness, the free-field conclusion follows from two wave equations and support. For two components consider the vector-valued commutator
```math
 D(z,y)=[X(y+z),X'(y)]\Omega.
```
It is a tempered distribution with causal support in $z$ and satisfies $\Box_z D=0$ and $(\partial_y-\partial_z)^2 D=0$. After spatial Fourier transformation in $z$, the first is the ordinary wave equation in $z^0$, so its data at $z^0=0$ exist as distributions in the other variables. One verification is to use the two-by-two evolution matrix with entries $\cos(t|\mathbf k|)$, $\sin(t|\mathbf k|)/|\mathbf k|$ and their derivatives. Multiplying the distributional first-order system by its inverse evolution gives a constant in time. The data have spatial support at $\mathbf z=0$ by causality. They are finite sums of spatial derivatives of the delta function with distributional coefficients in $y$ by the finite-order bound for tempered distributions. Thus away from $k=0$ the transform in $z$ is the signed massless shell multiplied by a polynomial in $k$, with coefficients distributions in the momentum $p$ dual to $y$. Equivalently in $z$ it is a finite sum of derivatives of the Pauli–Jordan solution. This latter representation from the initial data has no extra term at $k=0$.

The other wave equation multiplies the shell expression by $p^2-2p\cdot k$. For any fixed $p_0\ne0$ there is a neighborhood of $p_0$ and an open patch on each null sheet where this polynomial is nonzero. On those patches the polynomial amplitude vanishes as a distribution in $p$ on the neighborhood. Test in $p$ and use analyticity of polynomial restriction on each connected sheet to conclude vanishing on the entire punctured shell. No amplitude remains at the vertex, since a shell measure times a polynomial has no point atom there. Therefore the total momentum support in $y$ is zero. After smearing $z$, translation covariance makes this a translated Hilbert vector, so it is invariant. Simplicity makes the commutator on the vacuum a scalar times the vacuum, and local density gives a scalar commutator on the word domain.

With a scalar commutator, truncated vacuum functions of degree at least three are symmetric. Indeed interchanging adjacent factors changes their moment by the vacuum commutator times the moment with those two factors deleted. In the expansion over partitions those are exactly the terms in which the interchanged factors form a pair, using induction on the degree for all proper blocks. The spectrum condition on truncated moments follows from that on moments since the forward cone is closed under addition. Symmetry then restricts every individual momentum to the intersection of the two energy cones, namely zero. Separate the first smeared field by a translation. Its matrix coefficient against the other word is bounded and the zero-frequency part factors through the unique vacuum by the spectral theorem. All products of two-point functions involving this first field have no atom at zero when connecting it to the rest. Induction and the zero one-point functions therefore give zero truncated function in every degree at least three. This proves the Gaussian conclusion. Every subsequential limit is fixed by the same two-point function, hence convergence holds without a further choice of sequence.

These alternatives concern the **physical** stress, with ordinary continuum and volume limits already taken. In particular (38) says nothing by itself about null states orthogonal to every one-stress vector. In a gapless theory with $\gamma=0$ the remaining growth alternatives and the bounded cases in §7.1 are still possible.

## 8. The exact saving in arithmetic three-time tests

The trace can be made to give a **strict** improvement at every physical length in a modified three-time inequality. The cost is one measured change of tensor orientation. Here I identify the cost and the extent to which it can obscure the improvement in the requested temporal ratio.

Let
```math
 r_0=\frac{2^{-8}-3^{-8}}{1-2^{-8}},\qquad
 E_t(f)=r_0 f(t)+f(3t)-(1+r_0)f(2t),
```
and introduce the signed measurement
```math
 \mathcal J_t(f)=r_0\int_t^{2t}u^7 f(u)\,du
             -3^{-8}\int_{2t}^{3t}u^7 f(u)\,du .
```
The two positive measures in $\mathcal J_t$ have the same total mass, since $r_0(2^8-1)=3^{-8}(3^8-2^8)$. In particular $\mathcal J_t$ kills constants and is strictly positive on strictly decreasing functions. The comparison $E_t$ kills both constants and $t^{-8}$. Integrating the derivative of $u^8 f(u)$ separately on the two intervals gives, exactly,
```math
 t^8 E_t(f)=\mathcal J_t(-u f'(u)-8f(u)).
\tag{39}
```
Consequently (13)–(14) give **in every phase of the specified Wilson hierarchy and at every $t>0$**
```math
\begin{aligned}
 t^8 E_t(A)+\mathcal J_t(4A-6G)&=\mathcal J_t(-B)>0,\\
 9t^8 E_t(G)+\mathcal J_t(36G-4A-30Y)&=\mathcal J_t(C-5B)>0,\\
 t^8 E_t(P)+30\mathcal J_t(G-Y)&=\tfrac52\mathcal J_t(C)>0.
\end{aligned}
\tag{40}
```
All measurements on the left vanish in pure Maxwell theory. No vacuum subtraction is required in any of these combinations. The strict signs follow from (10), (15) and the physical trace anomaly. The formulas also hold for ordinary periodic readings after mesh removal and volume refinement, by the mixture identity. All integrals now stay within the physical interval $[t,3t]$, so compact quadrature suffices at the continuum level.

There is a quantitative improvement in the second line. Write
```math
 D_t=\mathcal J_t(C-5B),\qquad
 X_t=\mathcal J_t(36G-4A-30Y).
```
We have
```math
 D_t\ \ge\ \mathcal J_t(C)
 \ \ge\ \frac{2}{3}\big(63r_0-665\,3^{-8}\big)t^8 C(2t)>0 .
\tag{41}
```
Indeed $c(E)/E$ in (10) is nondecreasing since the kernel is a nonnegative multiple of $\sqrt{1-\sigma/E^2}$ on $E^2\ge\sigma$, extended by zero below. Thus $u^2C(u)$ is nonincreasing and the bound follows by replacing it by $(2t)^2 C(2t)$ on both intervals with the appropriate signs. The $C(2t)$ on the right of (41) is the connected pair. For a bound using only raw measurements, replace this factor by $C_{\rm raw}(2t)-C_{\rm raw}(3t)$, which is positive and at most $C(2t)$ by the spectral representation. At short distance, in fixed units,
```math
 D_t\log^2(1/t)\ \longrightarrow\
 \frac{27d_G}{4\pi^4}\big(r_0\log2-3^{-8}\log(3/2)\big).
\tag{42}
```
Here $(-B)/C\to1/4$ by (15), and the ultraviolet limits are uniform under the bounded range of dilations in the integrals.

Write $a(t)=(G(2t)-G(3t))/(G(t)-G(2t))$. Equations (40)–(41) give the following unconditional alternative on **each** arithmetic triple. Either
```math
 r_0-a(t)\ge \frac{D_t}{18t^8(G(t)-G(2t))}
```
or $X_t>D_t/2$. In fact their exact relation is
```math
 r_0-a(t)=\frac{D_t-X_t}{9t^8(G(t)-G(2t))}.
\tag{43}
```
This shows exactly how far an anomalous trace goes toward the desired scalar inequality. A strictly positive right side in (40) does not by itself force either a positive numerator in (43) or nonsummable relative savings. At a single length (43) concerns one scalar component. The operator inequality on a dense physical span needs the additional inference to a gap.

**Consequence for integer multiples of one physical time.** Suppose for some physical time $T_0>0$ and $\epsilon\in(0,1]$ the actual dynamics were to give
```math
 X_{nT_0}\le (1-\epsilon)D_{nT_0}
 \quad\text{for every sufficiently large integer }n .
\tag{44}
```
The special case $X_{nT_0}\le0$ requires only three orientations of the stress, with no trace term on the right of the test. With (44), Theorem 14 in [the arithmetic analysis](distant.md) applies to $G$ by §1. Hence there is a gap or else all of the following hold.

* $t^8 G(t)\to L_G>0$ and $\sum_n(r_0-a(nT_0))/n<\infty$ on the tail.
* $\int_0^\infty t^7 C(t)\,dt<\infty$, so the inverse cubic moment (26) is finite.
* There is a simple-vacuum conformal stress limit as in §§5–6, with $L=21L_G/2$. In the original theory the full two-point limits (24) then hold without subsequence selection.

To prove the second assertion in the gapless case, (41), (43), (44) and boundedness of $t^8 G(t)$ imply $\sum_n(nT_0)^8 C(2nT_0)/n<\infty$. By monotonicity of $C$, compare the integral on $[2nT_0,2(n+1)T_0]$ with its left endpoint. The ultraviolet contribution is finite by the anomaly. Thus $t^8C$ and $t^8B$ tend to zero at infinity. Apply §7.1 for the stress limit. For the full pair limits, $t^8A$ is bounded and its log derivative is $4t^8A+t^8B-6t^8G$ by (13). Integrating with factor $t^{-4}$ from the upper endpoint gives $t^8 A(t)\to3L_G/2$. Bounded second derivatives of $t^8G$ in log time imply the first derivative tends to zero. Equation (13) gives $t^8Y(t)\to L_G$.

For example, (44) together with
```math
 \sum_{n\ \mathrm{large}}
 \frac{D_{nT_0}}{n(nT_0)^8 G(nT_0)}=\infty
\tag{45}
```
would force the desired positive physical gap. The implication uses (43) and the first bullet. Neither (44) nor (45) has been established for the interacting theory here. The passage from an angular response involving only a fixed multiplet to a statement about the whole Hilbert space is via the compact charge theorem. It cannot be replaced by the assertion that a finite family of stress insertions spans all states.

The gapless example of §4.2 satisfies (44) eventually with $\epsilon=1/2$ and fails (45). To check the first assertion the massless improved factors give zero in both $D_t$ and $X_t$. In the massive factor $G_m(u)/C_m(u)\to0$. In fact both pairs are integrals over two scalar mass shells with damping $e^{-u(E_p+E_q)}$. The trace amplitude is a nonzero constant times $m_0^2$, while the mixed stress amplitude is a polynomial in the two momenta vanishing when both spatial momenta are zero. The normalized damped shell law concentrates there, since the total energy has its strict minimum there and the polynomially weighted complement of any neighborhood is exponentially suppressed relative to a smaller neighborhood. Thus $G_m/C_m$ is arbitrarily small on $[t,3t]$ for large $t$. In $\mathcal J_t(C_m)$ the subtracted interval is negligible relative to the first interval, by comparing $C_m(2t)$ with $C_m(3t/2)$ using the threshold $2m_0$. Hence $\mathcal J_t(G_m)=o(\mathcal J_t(C_m))$. The positivity of $\mathcal J_t(A_m)$ and $\mathcal J_t(Y_m)$ gives $X_t\le36\mathcal J_t(G_m)=o(D_t)$ as an upper bound. In (45) the numerator decays exponentially up to powers of $t$, and the normalized denominator before the factor $n$ has a positive massless limit. This distinguishes a strict temporal improvement from a saving whose cumulative size forces a gap.

**A limitation of linear spectral comparisons.** Suppose a real linear functional of finitely many stress component pairs and derivatives at strictly positive times, or of their compactly supported integrals on such times, annihilates the Maxwell pair and is nonnegative on every positive conserved Lorentz tensor pair. Its kernel on the massive spin-two column must vanish at every $\sigma>0$. Indeed testing a single shell gives a nonnegative continuous function of $\sigma$. The Maxwell spin-two weight is a positive multiple of $\sigma^2 d\sigma$, as seen by taking $\rho_0=0$ with the same total weight as in (22). It reproduces the traceless Maxwell tensor by (10), (13) and rotations. The integral of the nonnegative kernel against this full-support measure vanishes, so the kernel is identically zero. Strict gain from such a linear comparison alone can therefore come from other polarizations. Equations (40) illustrate this restriction. A successful estimate on $X_t$ has to use more information about the dynamical measure or correlations than shell positivity and conservation.

## 9. Verification and remaining work

The source audit in §1 concerns the actual November refinement. The infrared argument here establishes identities, sufficient conditions and alternatives for that hierarchy. It does not derive the necessary strict temporal saving over an unbounded set of physical scales. In particular, none of the following is shown to be excluded by the microscopic Wilson dynamics.

* Growth of $t^8 G(t)$ and an additional normalization under which the surviving infrared tensor loses its charge action.
* A bounded response with a persistent trace continuum and the compensating orientation difference (37).
* A genuine conformal stress sector in an infrared scaling limit, with interactions or the anomaly surviving at finite lengths in the unscaled theory.

The conformal-sector alternative uses an operator compactness argument and a separate check of the quadratic charge on the vacuum. Earlier [work on infrared density](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/infrared-density.tex), [the infrared boundary](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/sharp-boundary.tex), [radial stress](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/radial-stress.tex) and [null spectra](https://github.com/nazeeh111/open-physics/blob/d6643aa30430a2c174241be50e86c893156188f3/problems/yang-mills-existence-mass-gap/paper/null-spectrum.tex) studies related spectral limits and lower bounds. The argument here requires no positive threshold for the trace. Its conditional conformal conclusion concerns the stress-generated limit along some sequence. The current commutators in the original hierarchy are Poincaré commutators.

### Independent challenges

1. **Check the domain on the chosen phase.** From the November sources with the fixed refinement, keep a single map $L.J\,i$. Starting with a compact word $w$, evaluate the ordered limit for $(v,f)::w$ with the same map and compare on the common domain, including the time-axis sign and the reflected adjoint. Check whether the regularized inverse in (8) preserves that domain of smooth energy vectors. A change of unitary between words or a limit only in unweighted Hilbert norm at the unbounded leftmost operator would invalidate the route to the local projections.
2. **Try to realize a broken quadratic charge.** Start with a traceless, dilation-covariant four-dimensional stress with the local Poincaré charges and (27). Seek a compact word $X$ with nonzero limiting commutator expectation in (33). The test in §6.3 reduces this to a generalized dimension-one vector with a nonzero projection onto the massive spin-two space. The point requiring scrutiny is whether locality across the full spacelike region implies the claimed Laurent polynomial bound on every complex boost curve, even though $X$ has no prescribed finite tensor law.
3. **Test the Wilson sign with both orientations.** Use the calibrated labels in one fixed phase, take the mesh limit at each fixed period and then the chosen volume refinement, and evaluate $X_t,D_t$ on the physical intervals $[nT_0,3nT_0]$. Derive (44) and (45) from the Wilson weights with errors valid after these limits, or find a failure of one inequality in that same class. A proof for finitely many $n$ would need an independent argument covering all later terms. The tensor in (22) and the true-charge product of §4.2 test different possible shortcuts.

### Replay

Run the following from the directory containing both the investigations and checks directories.

~~~sh
python3 -IB checks/ward.py
python3 -IB checks/ward.py --source tmp/november/lean
~~~

The second command checks named fragments and a fixed digest of 45 source ranges in a local copy of the November Lean tree. When the distribution's source manifest is present, it also compares all 39 cited files with that manifest. These are exact arithmetic and source consistency checks only. None certifies a Wightman reconstruction, the conformal argument, the physical mass gap or a Lean theorem.

