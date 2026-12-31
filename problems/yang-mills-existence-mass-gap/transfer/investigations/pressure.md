# Short physical periods on the selected Wilson trajectories

30 December 2026. This paper proof takes the represented histories of the October and November submissions as external mathematical inputs. It does not require an infrared estimate. It bounds the **number** of states and is consistent with arbitrarily small excitation energies.

## 1. Result

Take a compact matrix group $G$ with nonabelian simple real Lie algebra, in a fixed faithful unitary representation of degree $d$. Central quotients and disconnected images are allowed. Use probability Haar measure, inversion on link reversal, and Wilson density proportional to $\exp(-\beta\sum_p w(U_p))$ with one face per site per positive orientation and
```math
 |A|^2=d^{-1}\operatorname{Tr}(A^*A),\qquad
 w(U)=1-d^{-1}\operatorname{ReTr} U=|U-I|^2/2 .
```
Use mesh $a_N$, physical side $P$ in all four directions, and the bare coupling $\beta=\beta_{N,P}$ of one of the specific trajectories in §2. Fix the length unit by $a_0=1$.

**Theorem.** Let $T$ be the Wilson transfer on the spatial three-torus of physical side $P$, with step $a_N$. Put $R=T/\|T\|$. For each fixed physical $\tau>0$,
```math
 \limsup_{N\to\infty}\log\operatorname{Tr} R^{\tau/a_N}
   \le C_\tau P^3 \exp\!\left(C_\tau\sqrt{\log(2+P)}\right).
 \tag{1}
```
The constants may depend on the group, representation and chosen history, independently of $P$. The conclusion holds also for $\tau_N\to\tau$. Fractional powers in (1) denote spectral sums. Only periods of integer lattice length are used in the proof. Every comparison uses the **original bare coupling**.

A local version of the signed-sum estimate in §10 improves this to $C_\tau P^3$ and permits all short physical times down to four lattice steps. The proof of (1) does not need that refinement.

At $\tau=2d'_0$ this gives $L(P)$ in the section *Two time intervals measure a thermal variance* of the [accompanying paper](../paper/labels.tex), since $\log(1+L(P))=O_\tau(1+\log P)=o(P)$. Take the cutoff limit at each fixed $P$ before the chosen volume limit.

**Proof strategy.** A smaller periodic lattice can be embedded into the original one by repeating a single configuration. This places it on a set of measure zero. An estimate in expectation for the original law would give no comparison there. We first control regular coordinates and signed activities pointwise in §§4–5. Section 6 shows that the smaller Wilson lattice has appreciable probability of the required geometry, provisionally assuming a bound on the pressure at an even smaller side. Section 7 compares integration on repeated configurations with ordinary integration one scale at a time. Section 8 closes the recursion in the side length. Only §9 changes from pressure to the normalized transfer.

The proof adapts [Abdul-Hadi, *Shorter periods at fixed bare coupling for a Wilson trajectory*](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/periodic-pressure.tex) and the local gauge and convexity arguments in [*Posterior information*, §§2, 3 and 5](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/posterior-information.tex). Their main results are not assumed. We allow a slowly volume-dependent starting scale to estimate errors on the entire torus, with a loss of $P^{o(1)}$ in (1). We enclose bad boxes in disjoint rectangles so each outer boundary is a three-sphere. This permits repair in any of the groups above. A direct relative factorization of the signed sum replaces the expansion of its logarithm.

## 2. Which trajectories are covered

Paths in the following paragraphs are relative to the October [YM submission at 319ecd5274](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission) or the [November package at c1bb5a5566](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317/lean). Section 11 checks source identities. No equality of independently chosen trajectories is used.

* In October, [Independent/ConstructionRun, lines 14–31](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Independent/ConstructionRun.lean#L14-L31) chooses a run with a witness of the predicate *Funded*. [Nonperturbative/Continuum, lines 28–46](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Nonperturbative/Continuum.lean#L28-L46) uses this same run before refining the volume sequence, as does *Nonperturbative/Headlines*. Keep that explicit choice, since the final public existential statement omits the numerical data.
* The [November existence proof](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Existence/Solution.lean#L27-L43) chooses its own such run. The [November matching proof](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/Comparators/Matching/Solution.lean#L9-L12) uses another explicit construction. By [PublishedLattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/PublishedLattice.lean#L11-L22), [WilsonGraphPaperCorrelations](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Integration/WilsonGraphPaperCorrelations.lean#L74-L129) and [PreElectedPublication, lines 48–52](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/WilsonProof/NativeSupport/ContinuumConstruction/PreElectedPublication.lean#L48-L52), its family is the Wilson family of the paths of a [Construction $E$](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Public/World.lean#L43-L50). In Lean notation, **E.receipts.way.paid** supplies *Funded* on those paths by [Election, lines 48–86](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Warehouse/Election.lean#L48-L86) and [Broad.paid](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/R2I/Campaign/Accepted.lean#L113-L120). [Public/Elected, lines 24–28](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Public/Elected.lean#L24-L28) exhibits selection, the penalty and support exponent directly. [NativeLattice](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/PerturbativeMatching/NativeLattice.lean#L12-L23) copies the native period, mesh denominator and bare coefficient unchanged. This use of the construction needs no identification of its perturbative prescription.
* In each case, [FullVolume/Cross, lines 30–54](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/FullVolume/Cross.lean#L30-L54) and [Source/Construction, lines 24–45](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Source/Construction.lean#L24-L45) give the selected history via the run's *makes.wilson*. The levels of its family are the same as in *Funded.fixed*. Indeed *Issue.trail* in [Extra/SOURCE_HISTORIES/Issue, line 102](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Extra/SOURCE_HISTORIES/Issue.lean#L102) uses [Recipe.make, line 56](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Shoot/Race.lean#L56), which returns precisely those levels. [Funded, lines 60–73](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/R2I/Campaign/Accepted.lean#L60-L73) fixes the support exponent at 100 and its *stoves* field supplies [Offstage at every stage](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OPE/Therm/Request.lean#L12-L27).

### The quantitative inputs

At level $i$ put
```math
 a_{i+1}=a_i/L_i,\qquad b_i=b_*+s_0\log(1/a_i),\qquad
 H_i=\exp((\log\log b_i)^2),\quad B_i=\lceil(\log b_i)^2\rceil,\quad
 t_i=H_i/\sqrt{b_i}.
 \tag{2}
```
Here $b_i$ is a reference inverse coupling, unrelated to the stride in the accompanying paper. The actual coefficient is $\beta_i\in[b_i/2,2b_i]$, possibly depending on $P,N$. Positivity of $s_0$ follows from [Gauge/Casimir, line 174](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Gauge/Casimir.lean#L174). The ratios $L_i\ge3$ are odd, $P$ is divisible by four, and $L_i,J_i\le\log b_i$ with $J_i\ge4$ the profile index. Thus $b_{i+1}/b_i\to1$. Also $J_i\to\infty$, $J_{i+1}\le J_i+1$ and $L_{i-1}\ge2^{J_i^2}$ by the logarithmic cost inequality and the column bound from below by one. See [Lattice/Scale](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Lattice/Scale.lean#L28-L132) and [RG/History, lines 45–158](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean#L45-L158).

Write $W_i$ for the normalized density at level $i$ on the original torus. Its finest input is the [Wilson action](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Wilson/Law.lean#L23-L88) at $\beta=\beta_N$. The [selection and push identities](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/History.lean#L165-L247) hold pointwise on **all** configurations. With $K_i^P$ the kernel from level $i$ to $i-1$ at period $P$, put
```math
 W_{i-1}(Y)=\int W_i(X)K_i^P(X,Y)\,dX,\qquad
 \mu_i(X\mid Y)=W_i(X)K_i^P(X,Y)/W_{i-1}(Y).
 \tag{3}
```
Every denominator is positive by induction. These are finite-regulator Haar integrals. A weighted average of strictly positive final noise densities with nonnegative tag weights summing to one is pointwise positive. The scalar volume constants cancel because the kernels have unit mass and all pushed densities integrate to the same partition function. [RG/Push, lines 15–43](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Push.lean#L15-L43) handles arbitrary fixed output fields.

At each step abbreviate $b=b_i,H=H_i,B=B_i,t=t_i,L=L_{i-1},J=J_i$. The [patch rules](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Patch.lean#L29-L186) and [observation kernel](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Block.lean#L22-L203) use the following data.

* In a patch of radius $(J+3)L$ about each embedded coarse site, take a frame $h$ rooted at identity. On the regular branch it minimizes the mean of $w(h_x P^\ell_{xy}h_y^{-1})$ over patch sites $x,y$ and coordinate path orders $\ell$, where $P^\ell_{xy}$ is transport. The branch test is a fixed positive upper cutoff on these chords in every root-based axial frame.
* On a coarse edge $e=(c,c')$ take connectors $h_{c,x}P_x h_{c',x}^{-1}$ where $P_x$ is straight transport between corresponding offsets. With deterministic probability weights on offsets, $Q_e$ minimizes the weighted mean of $w(\text{connector}\cdot Q_e^{-1})$ when its minimum is below a fixed positive cutoff. Both regular choices are unique on their respective branches. Elsewhere there are independent site tags followed by conditionally independent edge tags, with identical local rules on translated patches.
* Finally draw $Y_e$ independently given the predictions, with density proportional to $\exp[-\kappa\beta_i w(Y_e Q_e^{-1})]$ at fixed $\kappa>0$. Thus $K_i^P$ is the average likelihood. The kernels are gauge covariant with output gauge restricted to embedded vertices and covariant under signed coordinate permutations and translated output grids by *BlockControl*. A level-$i$ plaquette reads finest data and independent auxiliary draws within radius $C(J_i+1)a_i$, summing the finer radii geometrically. In level-$i$ steps this is $o(L_{i-1})$. Events with disjoint dependence sets use disjoint draws. The same local formulas give a kernel $K_i^s$ on a shorter torus when patches fit, without separate calibration there.

For $i<N$, the density has the pointwise form
```math
 W_i(X)=Z_{*,i}^{-1}e^{-S_i(X)}\,g_i(X).
 \tag{4}
```
The constant volume term cancels in normalization. Both $W_i$ and $g_i$ are positive even when the expansion of $g_i$ has negative terms. Let $d_p=|X_p-I|$. A vertex is flagged if incident to a face with $d_p>t$.

1. [RG/PathActions, lines 139–242](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/PathActions.lean#L139-L242) gives $\beta_i c_2 d_p^2/2$ for $d_p\le t$ and $\beta_i c_1 t d_p$ otherwise. Here $1\ge c_2>16c_1>0$, $1/c_1\le C\log b$. The upper bound on $c_2$ follows from the metric identity. Nonnegative squares $\beta_i|\mathrm{row}|^2/2$ have a selector requiring $d_p\le t e^{\operatorname{dist}(x,p)/\lambda}$ at anchor $x$ with $\lambda\le C\log b$. This reads only $O(B)$ distance, since chords are at most two. These estimates hold after signed coordinate averaging.
2. Each row uses transported curvature slots, from [Gauge/Colors](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L104-L184) and [RG/PathActions, lines 38–136](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/PathActions.lean#L38-L136). They are smooth and bounded by the face chord. Other terms use products of two, three or four slot components, killed if their footprint has a flag. The prefactor is one for two slots and $\beta_i$ for three or four. Per anchor the coefficient sums weighted by $e^{\sigma l}$ with $l$ total path length including face perimeters are bounded by $C\log b$ for rows and cubic and quartic products, and $2H^{1/J}$ for quadratic products. Also $\sigma^{-1}\le C\log b$. All these bounds are $H^{o(1)}$.
3. For support $A$, let $\ell(A)$ be the least number of radius-$B$ balls covering $A$ with connected union, with adjacency at maximum distance one. The [support convention](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Lattice/Support.lean#L48-L71) implies $\operatorname{diam}A\le C B\ell(A)$. [RG/Activities, lines 70–135](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Activities.lean#L70-L135) and [RG/Masks](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/Masks.lean#L32-L168) give the regular additive remainder. Its terms vanish off the healthy supports. On them the value, first and second left derivatives on individual links in unit directions, multiplied respectively by $1,t,t^2$, are bounded by coefficients $c_A$ with $\sum c_A e^{100\ell(A)}\le b^{-11/10}$ per anchor. Indeed the directional bounds include single-link directions scaled by $t$ and lists of two such directions. Supports contain their anchors. Flag tests can add one step to a reading radius.
4. In $g_i$ a term $u_\alpha$ of support $A_\alpha$ has a nonempty inventory $I_\alpha\subset A_\alpha$, vanishes unless the flags in $A_\alpha$ are precisely $I_\alpha$, and reads internal links and flags there. A family contributes the product of its terms if its supports are disjoint and its inventories cover **all** flags. The bound is
```math
 \sup_x\sum_{\alpha:x\in A_\alpha}e^{100\ell(A_\alpha)}
                  \|u_\alpha\|_\infty\le e^{-H^{1/5}} .                            \tag{5}
```
This follows from the forced budget and [absolute summability](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/RG/ActivityBounds.lean#L40-L83). Terms with identical supports and inventories can be combined. For **any prescribed subset** of flags covered exactly, even with extra forbidden sites, the absolute sum of products is at most one. Induct on cardinality, applying (5) at the first uncovered flag. Thus $|g_i|\le1$.

At $i=N$ use the bare Wilson action with $g_i=1$. Constants may be adjusted at a sufficiently large fixed lower bound $b_{\min}$ independent of $P,N$.

## 3. Why a mild volume dependence helps

Let
```math
 k_0(P)=\min\{i:b_i\ge b_{\min}+\sqrt{\log(2+P)}\}.
```
Work only at $i\ge k_0(P)$. The number of sites $v_i$ of the **large torus** satisfies
```math
 v_i=(P/a_i)^4\le e^{C b_i^2}.                                                     \tag{6}
```
At the same time $b_{k_0(P)}\le C(1+\sqrt{\log(2+P)})$ by minimality and the bounded successive ratios. A factor $a_{k_0(P)}^{-C}$ costs at most $P^{o(1)}$ as $P\to\infty$.

Changing $k$ links changes $\log W_i$ by at most $C b k$ by the bare action or the last independent output likelihood. It changes $S_i$ by at most $k b^{1+o(1)}$. For the latter bound give each term at $x$ a radius $r$ containing all its reads. Use total route length plus $O(B)$ for path terms including selectors, and $C B\ell(A)$ for regular terms. The sum of sup norms per anchor weighted by $e^{c r/B}$ is bounded by $b^{1+o(1)}$, expanding row squares into pairs. Charge half the exponent for distance to the changed link and sum over anchors at cost $O(B^4)$. Similarly, discard products longer than $r_0=b^{18}$, truncate rows before squaring at that length, and drop regular terms of radius above $r_0$. The error in the entire action is at most
```math
 v_i b^{1+o(1)}e^{-c r_0/B}\le e^{-b^{16}} .                                      \tag{7}
```
Distances at level $i$ are periodic maximum distances in units of $a_i$, assigning links to initial vertices. Integer radii may be rounded down. Set
```math
              \rho=b^{24},\qquad D=b^{30},\qquad
              u=H^{4/5}/\sqrt b,\qquad u_0=H^{3/5}/\sqrt b .
```

## 4. Reading one step in a fixed gauge

In each disjoint cube of $L^4$ sites around an embedded coarse vertex, use the vertex gauge equal to identity at its center which puts a coordinate tree at identity. Under the Haar change of variables the old tree links are independent of all transformed nontree links, which still have product Haar law. Indeed condition first on the tree variables, then use left and right invariance. Since the gauge is identity at each center, $W_i K_i^P$ uses only the transformed nontree links by covariance. This gauge commutes with repetition on compatible shorter periods.

Write $Z_e$ for a transformed link, including the fixed tree values. Its background $h_e$ is identity inside a cube, or the corresponding coarse $Y$ link for an edge between adjacent cubes. Mark the initial site of every nontree edge which fails the following open test in the coordinates of a fixed orthonormal Lie basis near the identity.
```math
 Z_e=\exp(A_e)h_e,\qquad |A_e^\alpha|<u\quad\text{for every coordinate}.
```
Here a link outside the chart fails the test. The exponential chart and inner product use the normalized Hilbert–Schmidt metric. Also mark the embedded base of every coarse face of chord at least $u$. This is a deterministic test of $(X,Y)$. The marks are closed events. The rule can be applied to the original links by first forming the tree variables. The same rules will be used for the smaller tori.

### Regular neighborhoods

If a neighborhood is free of marks then the fine plaquette chords in its interior are at most $C u$, since background plaquettes are identity or coarse plaquettes up to conjugation and orientation. Here and below allow margins given by a sufficiently large fixed polynomial in $\log b$, including all patches in the argument. In particular every such neighborhood fits inside a nonwrapping chart of the lattice. The relevant frame and prediction choices are regular and deterministic, with
```math
 |Q_eY_e^{-1}-I|\le C(1+\log b)^C u .
```
Their first two derivatives in $A$ have norm at most $C(1+\log b)^C$. Conversely, any mark implies a nearby fine plaquette of chord $>u_0$ or an actual final draw satisfying $|Y_e Q_e^{-1}-I|>u_0$.

Here are the details. A local gauge constant on each fine cube can put the background close to identity by transporting along coarse coordinate paths. Appending one edge to a coordinate path and comparing with the path to the new endpoint takes polynomially many elementary interchanges, each costing at most $u$ in chord, and cancellations. In this frame all nearby links are within $\epsilon=C(1+\log b)^C u$ of identity. Changes in the $A$ variables are orthogonal adjoint maps. The axial branch tests pass by the same path estimates. Comparing with the identity trial, the minimum frame cost is at most $C(1+\log b)^C\epsilon^2$. The score is an average of nonnegative terms and the number of terms is polynomial in $\log b$, so the terms for paths out of the center put each minimizing frame within $C(1+\log b)^C\epsilon$ of identity. At identity its constrained Hessian is
```math
 n^{-2}\sum_{x,y}|\xi_x-\xi_y|^2\ge n^{-2}\sum_x|\xi_x|^2,\qquad \xi_0=0 ,
```
where $n$ is the number of patch sites. Derivatives through order three are polynomially bounded in $\log b$ by the product rule and unitarity. All factors are smooth in the charts, and any fixed polynomial in $\log b$ times $u$ tends to zero faster than any inverse power of $\log b$. The Hessian therefore remains above $1/(2n^2)$ on the small charts. The implicit function theorem with these bounds gives the stated derivatives. For the prediction, closeness of the connectors and the weighted triangle inequality give the analogous closeness of any minimizer. Its Hessian at the identity is the identity. The same differentiation works, and its minimum lies below the fixed branch cutoff. The arguments hold on slightly enlarged charts. They apply in the original gauge by equivariance of the minimizing formulas and uniqueness. Conversely, with fine chords and draw errors at most $u_0$, an axial gauge on a larger patch puts all fine links within $C(1+\log b)^C u_0$ of identity by path interchanges. Thus predictions and measured coarse links are also that close. Putting back the rooted trees costs only another polynomial in $\log b$. The relative errors and coarse chords obey the claimed tests since $(1+\log b)^C u_0=o(u)$ for any fixed $C$.

### Conditional convexity

Fix the output $Y$ and freeze any nontree links. Require all remaining, free, links to lie in the open coordinate cubes and be at distance $\ge\rho/2$ from every mark for all choices in those cubes. Write $S_i^{(0)}$ for the truncated additive action of §3. The potential on free links, excluding the signed factor, is
```math
     \Phi=S_i^{(0)}-\log K_i^P-\sum_{e\ {\rm free}}\log J_{\rm Haar}(A_e).
```
Here $J_{\rm Haar}$ denotes the positive smooth Haar Jacobian. Up to a constant, the likelihood term is a sum of local smooth terms. Indeed every bond near a free variable has deterministic prediction and its likelihood factors out. The nondeterministic factors use only primitive site and edge randomness and data close to marked sites, so their integral factors over separated neighborhoods. For large $b$ we have on the closed free cubes
```math
 \nabla^2\Phi\ge b^{1/2} I,\qquad
 \max_j\left(|\partial_j\Phi|+\sum_l|\partial_j\partial_l\Phi|\right)\le b^2,
 \qquad \Phi_{jl}=0\text{ beyond distance }C r_0.                                 \tag{8}
```

To prove this, derivatives touching free variables meet only regular neighborhoods because $r_0=o(\rho)$. Selectors are on and masks are inactive there, since $Cu<t$. Write $F_p=Z_p-I$ and $B_e=Q_eY_e^{-1}-I$. For variations $v$ extended by zero to nonfree links, the face and likelihood squares give the lower bound
```math
 \nabla^2\Phi[v,v]\ \ge\
 \frac{c b}{\log b}\left(\sum_p|D F_pv|^2+\sum_e|D B_ev|^2\right)
                -b^{1/2+o(1)}\|v\|_2^2 .                                       \tag{9}
```
Include only faces and bonds that can read a free variable. The residual second derivatives of these squares have a factor $F_p$ or $B_e$, hence a cost $b^{1/2+o(1)}$ in absolute row sums by regularity. Row squares have a positive derivative square and a residual with row value at most $H^{o(1)}Cu$. Each differentiated slot costs at most a polynomial in its length by unitarity and the product rule. Counting anchors and second links for each length costs at most another polynomial, absorbed by half the exponential weight of §2. The three- and four-slot terms retain at least one undifferentiated slot, and the two-slot terms lack a $\beta_i$ multiplier. For the regular remainder, the conversion from left derivatives costs bounded coefficients, and counting anchors and second links gives a bound $C(1+B)^C b^{-11/10} t^{-2}$ in absolute row sums. This follows by summing the polynomial volume factors at radius $C B\ell$ against $e^{-100\ell}$. The smooth Jacobian costs $O(1)$. This proves (9) and the upper estimates in (8), with uniform convergence through two derivatives.

At the identity configuration, fix a free link $f=(x,y)$, and a local rectangular patch including its endpoint cubes, the prediction patch for any crossing coarse bond, and coordinate paths in it. The linearized plaquette derivatives are the oriented curls $dv$. If $\varphi(z)$ is minus the sum of $v$ along a coordinate path from a corner to $z$, step interchanges give
```math
 \|v-\partial\varphi\|_{\infty,\mathrm{local}}
   \le C(1+\log b)^C\max_{\mathrm{local}} |dv|,\qquad
 \partial\varphi(x,y)=\varphi(x)-\varphi(y).
```
The path from center $c$ to $x$, across $f$, then to center $c'$ has sum $v_f$ since tree variations vanish. For $c=c'$ the curl bound suffices. For $c\ne c'$, prediction covariance before tree fixing, differentiated at the identity, gives $D Q_{cc'}(\partial\varphi)=\varphi(c)-\varphi(c')$. Thus $|v_f|\le |D Q_{cc'}v|+C(1+\log b)^C\max_{\mathrm{local}} |dv|$. At an actual regular configuration use the preceding blockwise gauge. It preserves zero tree variations, and first derivatives differ from the flat ones by at most $C(1+\log b)^C u$ by the second derivative bounds. Squaring and summing over $f$ costs at most another polynomial in $\log b$ by local multiplicity. The perturbation times $\|v\|_2^2$ is absorbed at large $b$, giving
```math
 \|v\|_2^2\le C(1+\log b)^C\left(\sum_p|D F_p v|^2+\sum_e|D B_e v|^2\right).
```
Substitution proves (8).

### A bound after integration

Suppose two sets of frozen data can each take one of two values, the first set at distance $>3\rho$ from the second. Assume the same free cubes and the preceding regularity in all four combinations. For
```math
 A_{jl}=\int e^{-\Phi_{jl}(x)+\Phi_{jl}(0)}\,dx,\qquad j,l\in\{0,1\},
```
we claim
```math
 \left|\log\frac{A_{00}A_{11}}{A_{01}A_{10}}\right|\le e^{-c b^4}.               \tag{10}
```
After subtracting their origin values the potentials are $\Psi,\Psi+f,\Psi+g,\Psi+f+g$, by finite range and deterministic nearby predictions. Interpolate by $\Psi+s f+t' g$ for $s,t'\in[0,1]$, a convex combination with the same bounds (8). The mixed derivative of the log integral is the covariance of $f,g$ under the interpolated measure. Their derivative supports are separated by at least $2\rho$ and their squared gradient norms are bounded by $C v_i b^4$.

For a potential $\Xi$ obeying (8) and probability $d\nu\propto e^{-\Xi}dx$ on the product of closed coordinate intervals, the covariance is at most
```math
 2 b^{-1/2}\exp(-b^{-20}\operatorname{dist}(\operatorname{supp}\nabla f,
                       \operatorname{supp}\nabla g))
                     \|\nabla f\|_{L^2(\nu)}\|\nabla g\|_{L^2(\nu)}
```
in modulus. Supports here are sets of differentiation indices, measured at their associated lattice sites. Constant functions give zero covariance. Otherwise solve $\mathcal L v=f-\nu(f)$ with zero mean and Neumann boundary, where $\mathcal L=-\Delta+\nabla\Xi\cdot\nabla$. Existence in $H^1$ follows by the box Poincaré inequality and positive upper and lower density bounds at this finite regulator. The unweighted Neumann equation has right side $f-\nu(f)-\nabla\Xi\cdot\nabla v\in L^2$, obtained by testing against $e^\Xi$ times a test. Its finite cosine sums converge in $H^2$ by orthogonality of the differentiated sine and cosine series. Set $w_j=\exp(b^{-20}\operatorname{dist}(j,\operatorname{supp}\nabla f))$. Pair $\mathcal L v$ with $\sum_j w_j^2(-v_{jj}+\Xi_j v_j)$ and integrate by parts to get
```math
 \int\sum_j w_j^2 f_j v_j\,d\nu
   =\int\left[\sum_j w_j^2|\nabla v_j|^2
            +\sum_{j,l}w_j^2v_j\Xi_{jl}v_l\right]d\nu .
```
For finite cosine sums apply $\partial_j\mathcal L v=\mathcal L\partial_jv+\sum_l\Xi_{jl}v_l$ on the operator side. There is no boundary term because $v_j$ vanishes at the $j$ faces and its normal derivative vanishes at the others. Pass by $H^2$ convergence on that side and then use the equation for $v$ on the other. Replacing $w_j/w_l$ by one in the Hessian form on $(w_j v_j)$ costs at most $b^2(\exp(C b^{-20} r_0)-1)=O(1)$ in norm by the absolute row and column bounds. Absorb this in $b^{1/2}$ and apply Cauchy–Schwarz. The resulting bound on $\|w\nabla v\|_2$ tested against $w^{-1}\nabla g$ proves the covariance estimate. Integrate over the parameter square and use (6) to obtain (10).

## 5. A direct relative estimate for the signed factor

This is the point where closeness in absolute value would be insufficient. We need a comparison at repeated configurations on a set of Haar measure zero. We prove a deterministic factorization on a class of configurations where marked sites are sparse. The argument replaces the joined-partition comparison in the earlier articles.

Fix a subdivision of each coordinate circle into integer intervals of lengths in $[q,2q]$, with
```math
                       q=\lceil A_0/\sqrt t\rceil ,
```
for a sufficiently large fixed $A_0$. Call a closed four-cell bad if it contains some plaquette of chord $>t/C_0$, with $C_0$ chosen large after $A_0$. Use the union of the bad cells of two fields as the prescribed geometry. At each step $i$ use the pair marks of §4 at common $Y$. At the final retained level, where no observation is made, use the original coordinates and mark just the basepoints of faces of chord $\ge t/C_0$. In either situation every bad cell is within polynomial distance in $\log b$ of a mark by §4 and $u=o(t)$. Assume for either field that every walk of length at most $b^{29}$ visits fewer than $2^{17}t_0$ distinct marked sites, where $t_0=b^4/2^{40}$. A walk uses the sum of periodic maximum distances of consecutive sites. We will only use this lemma when the torus has side at least $b^{32}$.

### Disjoint repair boxes

A walk of length at most $b^{27}$ cannot visit the lower corners of $\lceil b^4\rceil$ distinct bad cells. Otherwise detour by $O(q)$ per cell to its nearby mark, well within $b^{29}$ in total. One mark can serve at most 16 cells since a grid interval enlarged by a margin polynomial in $\log b$ has overlap multiplicity at most two on each axis for $q$ large. This contradicts the two walk bounds.

Start with the prescribed bad cells as closed rectangles. Whenever two rectangles intersect, replace them by their axis-aligned bounding rectangle. Retain a list of the original cells assigned to each rectangle by this algorithm. The side lengths for a list of $h$ cells are at most $2qh$, by adding touching interval lengths. Before the first putative list reaching $\lceil b^4\rceil$ each merge occurs in a nonwrapping chart. Indeed one can lift its two touching rectangles consistently, with total side well below half the period. This first list would have at most $2\lceil b^4\rceil$ original cells. Their corners can be visited in any order at cost $O(q b^8)<b^{27}$, a contradiction. The construction therefore terminates with pairwise disjoint closed rectangles of size $h<b^4+1$ in this notation. A cell swallowed by a rectangle later joins its list by the same merging rule. Every boundary plaquette of a final rectangle lies also in an outside cell which is good. A flag-causing plaquette can have a vertex on the outer boundary without lying in it. The flag at that vertex will disappear when the adjacent interior plaquette is repaired, since no other bad rectangle touches the vertex. The rectangles are fixed by the common geometry, using a fixed order in all choices.

Each rectangle can be repaired while keeping its boundary fixed, so all modified plaquettes have chord $\le t$ and its flags disappear, including those on the boundary caused by interior faces. Here are details that also address the group quantifier.

* Small boundary plaquettes are trivial in $G/G^\circ$, the finite component group. The boundary is a cubical subdivision of $S^3$, so a vertex gauge puts all its edges in the identity component $G^\circ$. Indeed quotient transport between two vertices is path independent by simple connectivity and flatness on faces. Lift that vertex gauge pointwise and extend it arbitrarily to interior vertices.
* The compact connected group $G^\circ$ with simple Lie algebra has a compact simply connected cover $\widetilde G$ with finite central kernel $Z$. For instance the bi-invariant metric from the negative Killing form lifts to a complete metric of positive Ricci curvature with a uniform positive lower bound, so the cover is compact by Bonnet–Myers. Its discrete kernel is finite and central by connectedness. Lift each boundary link arbitrarily. On a small plaquette compare the resulting lifted holonomy with the unique near-identity lift. The central ratio is a $Z$-valued two-cochain, closed on elementary boundary three-cubes. To check this, the oriented product of the six ratios is independent of link lifts, is locally constant for small plaquettes, and is trivial for flat cubes by a vertex framing. Compactness excludes a sequence of counterexamples tending to flatness. Since $H^2(S^3;Z)=0$, multiply the link lifts by a central one-cochain so that all boundary plaquette lifts are small simultaneously. Their chord in a fixed faithful representation of the cover is at most $C t/C_0$ by local equivalence of metrics.
* Subdivide the full rectangle by the original intervals, each of length in $[q,2q]$. In the cover, set the unassigned coarse one-skeleton links to identity. Extend successively across the remaining two-, three- and four-cells, retaining the whole given boundary. In the cover, a boundary field with chords $\le A/q^2$ on its plaquettes extends with chords $\le C(A)/q^2$, for cells in these three dimensions. The constant is uniform in side ratios in $[1,2]$. The proof is given just below. Starting with $C t/C_0\le1/q^2$, the successive constants are independent of $A_0$. Choose $A_0$ large enough to have chords at most $t/2$ after projection, then $C_0$ accordingly. Undo the vertex gauge. Every changed edge is interior and no new flag appears. Distinct repairs may be done independently. Only pointwise existence of a completion is used.

For the elementary extension, follow the cubical argument in [*Conditional localization*, §3](https://github.com/nazeeh111/open-physics/blob/1b803a7a84a2621bacd2314d26511240eae3ca8d/problems/yang-mills-existence-mass-gap/paper/conditional-locality.tex#L350-L437). In dimension two let an $m$ by $n$ rectangle have total boundary holonomy $\exp Z$ starting at the lower left corner and proceeding to the right, with $\|Z\|$ bounded by the diameter in a bi-invariant metric. Take horizontal links equal to identity and vertical links in column $x$ equal to $\exp(x Z/(mn))$. Every plaquette then has holonomy $\exp(Z/(mn))$. The boundary has the prescribed product, so a vertex gauge obtained by following the perimeter restores the individual boundary values.

In dimensions three and four put the top and bottom faces in axial gauges. Interchanging $O(q)$ steps bounds every face link by $O(q^{-1})$ from identity. Extend the bottom frame up the walls by transport. The vertical links become identity, and each horizontal link changes by $O(q^{-2})$ per step, retaining the $O(q^{-1})$ bound. The two frames on the top rim differ by a map with neighboring jumps $O(q^{-1})$. On the scaled unit cube its piecewise linear interpolation followed by tubular projection is uniformly Lipschitz. Its domain is $S^1$ or $S^2$, and it extends since $\pi_1\widetilde G=\pi_2\widetilde G=0$. The latter statement follows from [Bott, Theorem A](https://doi.org/10.24033/bsmf.1472) applied to the based loop space, using $H_1(\Omega\widetilde G)=\pi_2(\widetilde G)$ since this group is abelian. To get a uniform Lipschitz bound, take a finite uniform net in the compact closure of the uniformly Lipschitz class. Extend each net member on a half-size cube by approximating a continuous extension by a piecewise linear map with tubular projection and correcting its boundary in a collar. Join each nearby map to the chosen net member across the outer collar by short geodesics. This gives a common bound by smooth dependence on the endpoints.

We now have boundary links $O(q^{-1})$ from identity. Project vertices of the outer half annulus radially in the rescaled maximum norm to the boundary and round to boundary vertices, fixing it. For every edge choose a bounded-length boundary path between the images, using original edges on the boundary and inverses on reversal. For any one annular plaquette the resulting loop has bounded length. It contracts using boundedly many boundary squares and cancellations because the incident faces visited by this short loop contain no opposite pair. Clamp the corresponding coordinates successively to their boundary values, sweeping each moving edge on a boundary face, then contract in the common face. Consequently the small logarithms of the four path transports have oriented sum $O(q^{-2})$ by the product expansion. Multiply each logarithm by a Lipschitz cutoff of its rescaled midpoint radius, equal to one at the boundary and zero through radius $2/3$. Adjacent cutoff differences are $O(q^{-1})$, so the curl remains $O(q^{-2})$. Exponentiate, set deeper links to identity and undo the boundary gauge. This proves the extension.

### Relative factorization without a logarithmic series

Join final rectangles at distances at most $b^{19}$ and call the resulting clusters $C$. No cluster contains $\lceil b^4\rceil$ original bad cells. Otherwise choose a connected subcluster reaching that many at its first crossing of this count. It has at most $2\lceil b^4\rceil$ such cells. Traverse a doubled tree between its rectangles and visit their corners. This costs at most $C(b^4 b^{19}+q b^8)<b^{27}$. Thus each cluster has diameter $O(b^{23})$, contains at most $C q^4 b^{16}\le C b^{17}$ sites, and different clusters have separation $>b^{19}$.

For any field $X$ whose bad cells are among the prescribed ones, call a term short if $\ell(A_\alpha)\le b^{37/2}$. Its reading region has diameter $O(B b^{37/2})=o(b^{19})$. A nonzero term reads a flag and thus lies near a single cluster. For each cluster let $g_C(X)$ be the signed sum of short exact covers of its own flags, with no other flags to cover, equal to one when there are none. Use only nonzero terms, so the inventory test excludes any term improperly reading an additional flag. Because different such neighborhoods are disjoint the short sum factors as $\prod_C g_C(X)$.

**Lower bound.** Keep $C$ and repair every other cluster. The short sum on that configuration equals $g_C(X)$ since its reads did not change. The full signed sum there is at least $\exp(-b^{73/4})$ for large $b$. Indeed repairing just $C$ as well makes the sum one. The last change costs $O(b^{17})$ links, with change of $\log g_i=\log W_i+S_i+\text{constant}$ at most $b^{18+o(1)}$ by §3. The absolute contribution of covers containing a long term is at most $v_i e^{-100 b^{37/2}}$ by selecting one long term, summing at one of its flags via (5), then summing possible completions in absolute value. Thus
```math
                g_C(X)\ge \tfrac12 e^{-b^{73/4}}>0 .                              \tag{11}
```

**Whole sum.** In any cover fix all the long terms first. A cluster is affected only if one of their supports meets a short support near it, or some inventory there is taken by a long term. A long term of cover length $l$ affects at most $C(1+B l/b^{19})$ clusters. In fact one can traverse the connected covering balls by a doubled tree of length $O(B l)$ and choose one contact per affected neighborhood. Distinct neighborhoods have separation at least $b^{19}/2$. In unaffected clusters the remaining sum equals $g_C(X)$, while in affected ones its absolute value is at most one by the exact-cover induction of §2. Relative to the full short product, (11) charges at most
```math
  (b^{73/4}+\log 2) C(1+B l/b^{19})\le l
```
in the exponent per long term for all sufficiently large $b$, since $l>b^{37/2}$. Sum over arbitrary nonempty sets of long terms using (5), bounding the resulting product of $1+e^l\|u_\alpha\|_\infty$ by its exponential majorant. The relative error is at most $\exp(v_i e^{-99 b^{37/2}})-1$. Therefore
```math
 \left|\log g_i(X)-\sum_C\log g_C(X)\right|\le e^{-b^{17}}.                      \tag{12}
```
For the bare level this holds with all factors one. Every term retained on the right has a specified reading set of diameter $O(b^{23})=o(\rho)$ under the common geometry. In particular, varying links at distance $\ge\rho/2$ from every flag, with those flags fixed, leaves that right side unchanged. For data varying independently in two regions at distance $\ge\rho/2$ and all four fields compatible with the same prescribed bad cells, the mixed difference of that right side vanishes. The estimate is pointwise, including on periodic repetitions.

## 6. Regularity on an auxiliary shorter torus

Let $Z(\mathbf r)$ be the **unnormalized** Wilson partition function with physical sides $\mathbf r=(r_1,\ldots,r_4)$ and fixed mesh $a_N$. Use the same $\beta_{N,P}$ regardless of $\mathbf r$. Put
```math
 p(\mathbf r)=\frac{\log Z(\mathbf r)}{\prod_j r_j},\qquad
 s_k=4a_k,\quad D_k=p(s_k)-p(P),\quad R_k=s_k^4 D_k .
```
A single argument means all sides are equal. The unmarked pressure is decreasing in each side of even lattice length. Indeed, integrating a slab at fixed spatial boundaries, splitting tangential action equally between adjacent slabs and using reflection for the next slab gives a kernel times its adjoint. The unnormalized integral is the trace of a power of that positive operator. The claim follows from monotonicity of sequence norms on its eigenvalues with slab thickness one lattice step.

Fix $k_0(P)\le k<N$. Write $s=s_k$, $v=s_{k+1}$. Increase $b_{\min}$ so $s<P$. Suppose for the moment that some $m$ satisfies
```math
        k+3\le m\le N,\qquad s/a_m\ge b_m^{32},\qquad D_{k+1}\le a_m^{-4}.          \tag{13}
```
Since $L_i\ge3$ and $b_{i+1}/b_i\to1$, we have $s/a_i\ge b_i^{32}$ throughout $i\ge m$. On the short torus of side $s$ start with the ordinary Wilson law at the original bare coupling. Apply the identical local rules to generate auxiliary fields by $K_i^s$ from $N$ down to $m$. These are well defined by the patch margins and local tag formulas. The regularity of the resulting fields on this short torus must be proved separately. We need no representation of type (4) on it.

For $i\in[m,N]$ tile the original and shorter boxes into cells of physical side $\ell=a_{i-1}$. All of $P,s,v$ are even multiples of $\ell$. Let $F\in[0,1]$ depend on finest links strictly inside such a cell. Write $p(r;F)$ for the pressure with the product of all reflected copies of $F$ across the cell seams inserted. Then for $\theta=(1-v/s)/(1-v/P)\ge1/2$,
```math
 p(s;F)-p(s)
       \le\theta^4[p(P;F)-p(P)]+(1-\theta^4)D_{k+1}.                              \tag{14}
```
In one direction fix the others with their reflected patterns. Integrating a slab of thickness $\ell$ and then the next reflected slab gives a product $B$ of a Hilbert–Schmidt kernel and its adjoint, independent of the number of repetitions. The integral for length $r$ in this direction is $\operatorname{Tr}B^{r/(2\ell)}$. The log is convex by Hölder on the eigenvalues. After division by the volume, the interpolation at $s$ between $v$ and $P$ gives weight $P(s-v)/(s(P-v))=\theta$ on the latter. Iterate on the term in which the new side is $P$. Each remaining term is at most the unmarked $p(v)$ by monotonicity and $F\le1$. Subtract $p(s)\ge p(P)$ to obtain (14). Zeros can be handled by first replacing $F$ by $\epsilon+(1-\epsilon)F$ and decreasing $\epsilon$ to zero.

Take $F$ to be the conditional probability given the finest links of one level-$i$ plaquette chord exceeding $u_0$, with its full dependence neighborhood inside the cell. At $i=N$ use the indicator. The same function works on both tori. Interior patches, coarse origins and the local rules are identical after lifting. Reflections in level-$i$ site planes preserve all finer grids. Covariance transports the conditional probabilities on the large torus, and the same holds on shorter embedded patches by extension of local inputs to the original torus. Products on distinct cells use independent auxiliary draws conditionally on the finest links. Thus
```math
                    \ell^4[p(P;F)-p(P)]\le-H.                                    \tag{15}
```
Indeed every failed plaquette costs at least $cH^{6/5}/\log b$ in the clipped term or bare action. This includes the linear branch above $t$. The other squares are nonnegative. The masked products cost at most $H^{o(1)}[b(t^3+t^4)+t^2]=o(1)$ per site, the regular remainder costs $o(1)$ and $|g_i|\le1$. The normalizer after removing the constant volume term is at least $\exp(-v_i H^{o(1)})$ by restricting all links to a ball of radius $c/\sqrt b$ about identity. There are then no flags, the positive squares cost at most a polynomial in $\log b$ per site, and the negative log Haar volume is $O(\log b)$ per link by the local Lie group chart. Each cell has $L^4\le(\log b)^4$ sites, proving (15).

On the short torus (14), (15) and (13) give $\ell^4[p(s;F)-p(s)]\le-H/16+L^4\le-H/32$. For differing events in distinct cells use the chessboard estimate. Its proof here is to integrate the intervening slabs between site seams and apply Schatten Hölder to the cyclic product at the even number of slabs. Each norm power repeats one slab and its reflected adjoint alternately. Iterate in each direction and divide by the same unmarked normalizer. Thus the joint probability is bounded by the product of the corresponding fully reflected probabilities each raised to the reciprocal count of cells. For an event in a different cell the single test is reflected back first, so the uniform bound applies to every position with the required margin.

For any prescribed $h$ distinct marked sites of §4, the probability they are all marked is at most $\exp(-c H^{1/2} h)$. Thin them greedily to a fraction at least $(1+\log b)^{-C}$ with disjoint search neighborhoods separated by several cell widths. For each kept site choose one of the polynomially many possible causes in §4. For the plaquette causes average the origin over $L$ level-$i$ residues per axis. Since the dependence margin is $o(L)$, at least half the selected plaquettes fit strictly inside distinct cells at one offset. Use the preceding chessboard estimate. For draw errors condition on the predictions and use independent likelihoods at cost $\exp(-c H^{6/5})$ each, absorbing their polynomial normalization. Keep the larger type in mixed lists and sum over the choices. Every fixed power of $\log b$ is $H^{o(1)}$. At the retained level $m$ mark the basepoints as in §5 and use $t/C_0>u_0$ directly. This proves the stated probability bound at every level.

Let $\mathcal G_i$ be the event that every walk of length at most $b_i^{29}$ visits fewer than $t_0=b_i^4/2^{40}$ distinct marks. It is open since each mark is a closed event and there are finitely many site subsets. For $h=\lceil t_0\rceil$ the ordered list of first visits has at most $v_i(C b_i^{29})^{4h}$ possibilities. Using (6) the failure probability is at most $\exp(-c b_i^4)$ for large $b_i$. Sum over $i$ using $b_{i+1}-b_i\ge s_0\log3$ to obtain
```math
               \Pr_s\Big(\bigcap_{i=m}^N\mathcal G_i\Big)\ge\tfrac12 .             \tag{16}
```
This is a lower bound in the actual auxiliary law at side $s$, with no conditioning on a prescribed coarse output.

## 7. Diagonal integration on the large torus

Write $M=(P/s)^4$, an integer, and $X^\uparrow$ for the $M$ periodic copies of a short field. Good fields lift to good fields because $s/a_i\ge b_i^{32}$ prevents the projection of a walk of length $\le b_i^{29}$ from identifying two distinct visited sites. The gauge fixing of §4 commutes with this lift, since $s/a_i$ is divisible by $L_{i-1}$ at each step $i>m$. With $\epsilon_i=e^{-b_i^3}$ we prove
```math
 \int {\bf1}_{\mathcal G_i}(X,Y)\,\mu_i(X^\uparrow\mid Y^\uparrow)^{1/M}\,dX
                   \le e^{8\epsilon_i}\quad(i>m),                                 \tag{17}
```
for every $Y$ on the short torus, and
```math
 \log\int {\bf1}_{\mathcal G_m}(X)\,W_m(X^\uparrow)^{1/M}\,dX
                   \le C b_m^{31}(s/a_m)^3.                                        \tag{18}
```

### A diagonal inequality

On a probability space $(E,\lambda)$ let $q_j$ be nonnegative finite product-measurable functions of $M-j$ arguments for $0\le j\le M$, including the scalar $q_M$. Assume there are jointly product-measurable probability densities $p_j(a\mid u)$ for all tuples $u$ of $M-j$ arguments and, pointwise,
```math
 q_{j-1}(a,u)q_{j-1}(a',u')
      \le e^\epsilon q_j(u)q_j(u')p_j(a'\mid u)p_j(a\mid u').
 \tag{19}
```
Then $\int q_0(a,\ldots,a)^{1/M}d\lambda(a)\le e^{\epsilon/2}q_M^{1/M}$. In fact for $u(a)=(a,\ldots,a)$ define $R_j(a)=q_{j-1}(a,u(a))/q_j(u(a))$ where possible and zero otherwise. A zero denominator forces zero numerator by (19), so the product telescopes also there. With $A_n=\{R_j\le n\}$, $z_n=\int_{A_n}R_j$, apply (19) to $u(a),u(a')$, multiply the resulting ratio inequality by $R_j(a)R_j(a')$ and take square roots. Upon integrating on $A_n^2$, Cauchy–Schwarz gives $z_n^2\le e^{\epsilon/2}z_n$. Monotone convergence and then Hölder on the product of $M$ roots prove the claim. This step needs pointwise densities on the diagonal, which an almost-everywhere specification can leave undetermined.

### A comparison that gives (19)

Fix $Y^\uparrow$ and work in nontree links on the large torus. Let $A_1,\ldots,A_M$ be copies of a set of coordinates. Use windows $\mathcal W_j$ of radius $D/2$ about their initial sites, with mutual distances greater than $2 b^{29}$. Coordinates outside these copies may either be integrated or held at common values. Fix a walk threshold $t_0\le T_*\le2^{16}t_0$. Write $\mathcal R_j$ for the open restriction that walks of length at most $b^{29}$ visit fewer than $T_*$ marks, except that walks touching one of the first $j$ windows may visit fewer than $2T_*$. The last restriction may be relaxed everywhere to $2T_*$. Let $q_j$ be the integral of $\mu_i$ with restriction $\mathcal R_j$ over the coordinates to be integrated and copies $A_1,\ldots,A_j$. Write $\widetilde q_j(a,u)$ for the same integral leaving $A_j$ at $a$. Then $q_j(u)=\int \widetilde q_j(a,u)\,d\lambda(a)$ for probability Haar on its coordinates. We prove
```math
 q_{j-1}(a,u)q_{j-1}(a',u')
       \le e^{\epsilon_i}\widetilde q_j(a',u)\widetilde q_j(a,u').                 \tag{20}
```
This implies (19) by normalizing $\widetilde q_j$. If $q_j(u)=0$, the numerator vanishes at **every** $a$, because any permissible point gives an open neighborhood in the fiber of positive Haar measure with positive density. Use the constant probability density in this case.

For (20) take the two configurations on the left. Include all their marked sites, all initial sites of $A_j$, and the entire exterior of $\mathcal W_j$. Join sites at distance $\le5\rho$ and freeze nontree links based within $\rho$ of the components. Distinct enlarged components are separated by more than $3\rho$. Keep any other fixed coordinates fixed. Call the union of enlarged components reaching $A_j$ the root. No component of the root reaches an exterior site. A simple chain from its last $A_j$ site to the first exterior site would need at least $\lceil b^4\rceil$ intermediate marks as $D/\rho=b^6$. The first $\lceil b^4\rceil$ could be visited within length $C b^4\rho<b^{29}$, contradicting the two walk bounds. The root stays within $C b^4 \rho+\rho=o(D)$ of $A_j$.

Stratify by the union of marked sites and union of bad cells as in §5. With $Y^\uparrow$ fixed the remaining free integrated links range over their full regular coordinate cubes. Indeed each chart test uses only its own link and the common output. A bad plaquette must be within polynomial distance in $\log b$ of a mark and so is deep inside a frozen component. Free variations cannot change the marked sites, the bad geometry or the walk restriction. The same is true after exchanging the root data. This exchange preserves the two unions since every bad face is entirely inside a single frozen component and the two fields have the same output. All four combinations therefore have the common geometry for (12). A walk missing $\mathcal W_j$ sees no changes. A walk meeting it cannot meet an earlier window. Before the swap its two counts were each less than $T_*$, so the new count in either field is less than $2T_*$. Hence images satisfy $\mathcal R_j$.

Let $V_{hl}(x)$ be the conditional density with the free-coordinate Haar Jacobian, using frozen root data from copy $h$ and other frozen data from copy $l$, with $h,l\in\{0,1\}$. Let $R_{hl}=\int V_{hl}(x)dx$ over the same free cubes. At $x=0$, the mixed difference of log densities is bounded by $4e^{-b^{16}}+4e^{-b^{17}}$ by (7), (12) and range. In fact the signed local terms touch at most one frozen set. Deterministic likelihood factors cannot touch both sets. The remaining averaged likelihoods factor over the separated frozen components by independence of the primitive choices, since only bonds near marks need such choices. The same product factorization works at every $x$. As $x$ varies, the signed short factors stay fixed, since every flag is within a polynomial distance in $\log b$ of a mark, and their read radii are $o(\rho)$. Thus the free-coordinate integral normalized by $V_{hl}(0)$ is governed by (10), up to the errors in (7) and (12). Consequently
```math
 \left|\log\frac{R_{00}R_{11}}{R_{01}R_{10}}\right|
       \le C(e^{-c b^4}+e^{-b^{16}}+e^{-b^{17}})\le \epsilon_i .
```
In an empty free set just use the comparison at the origin. On each stratum the root exchange permutes the frozen integration coordinates and swaps the external values on $A_j$. All other differing fixed values are outside the root. The preserved unions specify the inverse permutation uniquely. Thus there is no overcount on the right. Integrate and sum over strata to prove (20).

### The two applications

For (17) remove the original tree variables whose integrals equal one. Partition each short circle into an even number of integer intervals of lengths in $[100D,200D]$, possible since $s/a_i\ge b^{32}$. Color the half-open product tiles by the four parities of interval indices. Distinct periodic lifts of same-color tiles have mutual distance at least $100D$, including across seams. Process the sixteen colors successively. Use all the links of one color in a short period box as one argument $a$ of (19), with its $M$ copies as the $A_j$. Later colors are held at their repeated values. Earlier colors have already been integrated independently on the whole large torus. Thus (19) and (20) convert the integral over the repeated argument to the $M$-th root of the large-torus integral, at cost $\exp(\epsilon_i/2)$ for this color. Double the walk threshold after each color, starting at $t_0$. The final restricted conditional integral is at most its unrestricted value one, proving (17).

For (18) retain the original link coordinates. Fix a strip of width $4D$ on either side of each cut of the short period box, assigning links to initial sites. Repeat the strip data. The $M$ lifted interiors are separated by $>7D$ and can be integrated as the $M$ arguments of (19) in a single step. Use the same walk restrictions for the retained-level marks. The proof of (20) here just exchanges the $j$th interior, without regular-coordinate integration. Every face touching it uses only that interior and the common strip. Thus the two unions of marks and bad cells are preserved, the walk relaxation applies, and the mixed log difference of $W_m$ is bounded by (7) and (12). Use a window extending $D/2$ beyond the interior so all changed basepoints belong to it. The common strip separates it from all other interior windows by more than $2b^{29}$. The resulting unrestricted marginal on the repeated strip is at most $\exp(C b_m M |J|)$, where $|J|\le C D(s/a_m)^3$ is the number of short-strip links. Indeed the density ratio between any two assignments is bounded by this quantity by §3 and integration over common remaining variables. The marginal integrates to one. Taking the $M$-th root, integrating the short strip and including the diagonal cost proves (18).

## 8. Recursion in the short period

On $\mathcal G_i$ the actual short kernel satisfies
```math
               K_i^P(X^\uparrow,Y^\uparrow)=(K_i^s(X,Y))^M.                         \tag{21}
```
The site tags shared by neighboring bonds prevent simply asserting this equality on arbitrary fields. In the likelihood expectation, deterministic regular predictions can be taken outside. All remaining bonds use only data and independent primitive random variables within polynomial distance in $\log b$ of marks. Join marks within four times a common such radius. A connected component cannot contain $\lceil b^4\rceil$ marks by a doubled tree walk of length $<b^{29}$. Each component with all of its reads is contained in a ball of radius at most $C b^4(1+\log b)^C$, much smaller than the short period. Different components have disjoint primitive variables. Each lifts to $M$ disjoint copies, with the same local formulas. The expectations therefore multiply as in (21). Equivariance and uniqueness of the regular minimizers justify the assertion also before tree gauge fixing.

The short bare unnormalized density is $Z(P)^{1/M}W_N(X_N^\uparrow)^{1/M}$ by repetition. Multiplying by the auxiliary likelihoods and using (3), (21), the joint density on the good intersection is
```math
 Z(P)^{1/M} W_m(X_m^\uparrow)^{1/M}
     \prod_{i=m+1}^N\mu_i(X_i^\uparrow\mid X_{i-1}^\uparrow)^{1/M}.
```
Its integral there is at least $Z(s)/2$ by (16). Integrate from $N$ downwards, applying (17) for each fixed next field. No other remaining restriction involves the variable just integrated. Apply (18) at the terminal level. Since $\sum_{i\ge m}e^{-b_i^3}$ is uniformly bounded by (2), we conclude
```math
           R_k=\log Z(s)-M^{-1}\log Z(P)
                    \le C b_m^{31}(s_k/a_m)^3                                     \tag{22}
```
under (13).

For all $k\le N$ there is an elementary bound
```math
                 0\le R_k\le C b_N(s_k/a_N)^3.                                    \tag{23}
```
Compare the original torus with $M$ independent short periodic boxes, indexing links by their base sites in the same Haar space. Only faces crossing period cuts change. There are $O(M(s_k/a_N)^3)$ of them, each costing at most $2\beta$. Integrate and divide the log ratio by $M$. The lower bound is unmarked pressure monotonicity.

For $k_0(P)\le k<N$ take the first $m\ge k+3$ in the infinite numerical schedule with
```math
 A=s_k/a_m\ge b_m^{32},\qquad A\ge L_k R_{k+1}^{1/4}.
```
The last inequality is exactly $D_{k+1}\le a_m^{-4}$. Such $m$ exists by (2). For $m\le N$ use (22), and for $m>N$ use (23) and monotonicity of $b_i,1/a_i$, obtaining $R_k\le C b_m^{31}A^3$ in both cases. There is no use of fields past $N$. Minimality and $L_i\le C(1+\log b_m)$ for $i<m$ yield
```math
 A\le C(1+\log b_m)^3(b_m^{32}+R_{k+1}^{1/4}).
```
Indeed if $m=k+3$ there are only three ratios. Otherwise one of the size inequalities failed at $m-1$. Since $b_m=b_k+s_0\log(A/4)$, absorb $O(1+\log b_m)$ to obtain
```math
 b_m\le C(b_k+\log(e+R_{k+1})),\qquad
 R_k\le C(b_m^{128}+b_m^{32}R_{k+1}^{3/4}).
```
Backward induction now gives $R_k\le K b_k^{128}$ for all $N\ge k\ge k_0(P)$ with fixed $K$. The base case follows from (23). In the induction step $b_m\le C(1+\log K)b_k$ by bounded successive ratios, and $C(1+\log K)^{128}(1+K^{3/4})\le K$ at sufficiently large fixed $K$.

## 9. The normalized physical trace

Take the first $k\ge k_0(P)$ with $s_k<\min(\tau/4,1)$, keeping $b_k=O_\tau(1+\sqrt{\log(2+P)})$. The preceding comparison gives for every $N\ge k$
```math
 0\le p(s_k)-p(P)\le C b_k^{128}s_k^{-4}
                    \le C_\tau e^{C_\tau\sqrt{\log(2+P)}}.
```
Choose $r/a_N$ to be the largest even integer at most $\min(\tau_N,P/2)/a_N$, where $\tau_N=\tau$ or $\tau_N\to\tau$. Then $s_k\le r\le P/2$ for all sufficiently fine meshes. We use the bound at $r$ and monotonicity for larger times.

Write $W(r)=\operatorname{Tr}R^{r/a_N}$. The gauge-averaged transfer with square roots of spatial weights at its ends is positive by the positive tensor series of $\exp(\beta\,\operatorname{ReTr}(U^*V)/d)$ and commutation of the kernel with vertex gauge averaging. Its trace powers are the unnormalized periodic integrals. In particular $W(r)$ is decreasing and at least one. The exact identity
```math
 \log W(r)=rP^3[p(r,P,P,P)-p(P)]+(r/P)\log W(P)
```
and $p(r,P,P,P)\le p(s_k)$ imply $\log W(r)\le2rP^3[p(s_k)-p(P)]$. This proves (1), also for the unrounded time by monotonicity. No zero-temperature substitution for the periodic field law has been made.

The proof uses the specific history data in §2. It gives no uniform spectral exclusion from that state count alone. For example, positive levels $E_j=1/j$ in a finite system with only one excited state at each $j$ obey $\log W(\tau)\le\log 2$ as $j$ varies, although the positive threshold tends to zero. A positive spectral conclusion in the accompanying paper still needs its separate dynamical comparison on the periodic ensemble and the required identification of the measured continuum states.

## 10. An extensive bound by controlling changes locally

Here is a refinement independent of the availability of the starting scale in §3. It achieves the sharper bound
```math
 \limsup_{N\to\infty}\log\operatorname{Tr} R^{\tau/a_N}\le C_\tau P^3.                 \tag{24}
```
The main point is to avoid multiplying the logarithmic error by the volume of the large torus. We give the details separately so the simpler bound (1) can be used without this argument.

Take a fixed lower level $k_*$ with $b_{k_*}$ sufficiently large, independent of $P$. Drop (6). For a comparison at $s=s_k$ with $k\ge k_*$ put $v'_i=(s/a_i)^4\le e^{C b_i}$, since $s\le4$. Only the following replacement of (12) is necessary. On a common sparse geometry as in §5 write
```math
 \log g_i(X)=\sum_C\log g_C(X)+E(X).
```
If $X,X'$ are compatible with that geometry and differ on $k'$ links, then
```math
                    |E(X)-E(X')|\le 4 k' e^{-b^{18}} .                            \tag{25}
```
This concerns differences on the large torus and so permits an arbitrarily large number of remote flags. The individual factors in (11) are still positive. In proving (11), after all other clusters are repaired, at most $C b^{17}$ possible inventory flags remain. Thus $C b^{17}$ replaces $v_i$ in that proof.

### A convergent sum for the relative error

Let $N_C$ consist of the sites at distance $\le b^{19}/10$ from the cluster $C$, including its rectangles. Distinct such neighborhoods are disjoint, separated by at least $b^{19}/2$. All short supports contributing to $g_C$ and their one-step enlargements are inside $N_C$. Let $F_\alpha$ be the one-step enlargement of a long support $A_\alpha$ and write $l_\alpha=\ell(A_\alpha)>b^{37/2}$. Use the augmented set
```math
        S_\alpha=F_\alpha\ \cup\
              \bigcup_{C:N_C\cap F_\alpha\ne\varnothing} N_C .
```
It contains every initial site read by that long term, including its flag tests. A term with $u_\alpha=0$ on a given field can be retained as a formal possibility of weight zero.

Decompose a finite set of long terms into components for intersection of the $S_\alpha$. For each nonempty connected set $A$ of long terms put $S(A)=\bigcup_{\alpha\in A}S_\alpha$ and $l(A)=\sum_{\alpha\in A}l_\alpha$. Its real weight $z_A$ is zero if the original supports inside it intersect, or if a member is zero. Otherwise take the product of long weights in $A$, times one factor for each $N_C$ touched. The factor is the sum of short covers of the remaining flags of $C$ avoiding the original supports in $A$, divided by $g_C$. Remaining flags are the ones outside the long inventories. Unaffected clusters need no factor. Different components use disjoint enlarged supports, hence affect disjoint clusters, and conversely any collection of components with disjoint $S(A)$ is permitted. This proves the exact identity
```math
 \frac{g_i(X)}{\prod_C g_C(X)}=\Xi(\Lambda),\qquad
 \Xi(U)=\sum_{\substack{\mathcal A\ \text{pairwise disjoint in }S\\
                         S(A)\subseteq U\ (A\in\mathcal A)}}
                             \prod_{A\in\mathcal A} z_A(X).
```
Here $\Lambda$ is the large torus's vertex set and the empty product is one. The dependence of $z_A$ is contained in $S(A)$, since the geometry and cluster neighborhoods are held fixed for the comparison. One may combine the countably many original terms with equal support and inventory before this finite calculation. This is valid by (5) and disjointness.

The affected-cluster count and (11) give
```math
              |z_A|\le\prod_{\alpha\in A} e^{l_\alpha}\|u_\alpha\|_\infty.
```
Also $|S_\alpha|\le C b^{100}l_\alpha$. Indeed $|F_\alpha|\le C B^4 l_\alpha$, the number of affected clusters is $\le C(1+B l_\alpha/b^{19})$, and every $N_C$ has diameter $O(b^{23})$. For $a_\alpha=e^{2l_\alpha}\|u_\alpha\|_\infty$ put $\epsilon=e^{-b^{18}}$. Then
```math
                 \sup_x\sum_{\alpha:x\in S_\alpha} a_\alpha e^{l_\alpha}
                               \le\epsilon .                                      \tag{26}
```
For a fixed site, the original support of a contributing term must meet the one-step neighborhood of that site or the one-step enlargement of the unique $N_C$ containing it. The polynomial number of candidate sites is absorbed by $e^{-97 b^{37/2}}$ from (5). In particular
```math
 \sum_{\alpha':S_{\alpha'}\cap S_\alpha\ne\varnothing}
                 a_{\alpha'}e^{l_{\alpha'}}\le C b^{100}l_\alpha\epsilon\le l_\alpha.
```
Consequently $\sup_x\sum_{A:x\in S(A)}|z_A|e^{l(A)}\le\epsilon$. For a direct proof, a connected set containing a term $\alpha$ admits a rooted spanning tree at that term. Count all finite rooted trees with neighboring labels and distinct labels within each tree. At bounded height the sum of products of $a$ over such trees rooted at $\alpha$ is at most $a_\alpha e^{l_\alpha}$. Induct on the height using the previous inequality and the exponential series for unordered children. Indeed distinct child branches have distinct roots, so ordering $j$ children introduces a factor $j!$ before relaxing the disjointness constraint. Increase the height and sum over eligible roots at $x$ using (26).

### A deletion bound

For any $x\in U$ the following exact recursion separates collections by the member occupying $x$.
```math
 \Xi(U)=\Xi(U\setminus\{x\})+
       \sum_{A:x\in S(A),\ S(A)\subseteq U}
                     z_A\,\Xi(U\setminus S(A)).
```
By induction on $|U|$, all these partition sums are positive and the ratio $\Xi(U)/\Xi(U\setminus\{x\})$ differs from one by at most $\epsilon$. To verify the induction step start with $\Xi(\varnothing)=1$. Divide by the first term. The ratio multiplying $z_A$ is bounded by deleting the other sites in $S(A)$ one at a time, at cost
```math
             (1-\epsilon)^{-|S(A)|}\le e^{2\epsilon C b^{100}l(A)}\le e^{l(A)} .
```
The connected-set estimate proves the step. Now remove the initial vertices of the $k'$ changed links. The restricted sums for $X$ and $X'$ are identical because every weight remaining sees only unchanged data. Taking logs, at most $2\epsilon$ per deletion on each side proves (25).

### Remaining changes to the proof

* Replace (7) by its difference estimate $k'e^{-b^{16}}$ on changing $k'$ links, by the single-link tail argument of §3. In (10) keep a factor equal to the number of free links in place of $v_i$. At most $C v'_i$ are free in the application below.
* In §6 replace the count of first visits on the short torus by $v'_i(C b^{29})^{4h}$. The large-torus estimate (15) uses a volume ratio $L^4$ per cell, independent of any bound on $P$. Thus (16) is unchanged.
* For (17), each window $\mathcal W_j$ has at most $C v'_i$ sites because all its tiles lie in one short period box enlarged by $D/2$ and $D\ll s/a_i$. The root and the set of integrated free links are contained in that window. When bounding a mixed log difference, change the root in each of two fixed environments and use (25) and the difference form of (7). Similarly vary only the free data to estimate the change from the origin in the free integral. All resulting errors are at most $C v'_i(e^{-b^{16}}+e^{-b^{18}}+b^4 e^{-c b^4})\le e^{-b^3}$. All the other coordinates, however numerous, are fixed for these comparisons. The exchange in (18) also changes at most $C v'_m$ coordinates at a time. The diagonal inequality absorbs the number of copies exactly.
* Use $k_*$ in place of $k_0(P)$ throughout the recursion. For any fixed $\tau>0$, increase $k_*$ by a fixed amount so $4a_{k_*}<\min(\tau/4,1)$. The pressure difference $p(4a_{k_*})-p(P)$ is now bounded by a constant depending on $\tau$, proving (24).

The arguments for (1) and (24) share the source inputs, regular-coordinate estimates and diagonal integration. Each common step needs its own independent check.


### Quantitative time dependence

For $0<r\le4$, $4a_N\le r$, an even number of mesh steps and $N\ge k_*$, take the first $k\ge k_*$ with $s_k\le r$. If $k>k_*$ then $s_{k-1}>r$ gives $b_k\le C(1+\log(4/r))$ and $(r/s_k)^4\le L_{k-1}^4\le C b_{k-1}$. If $k=k_*$ the corresponding factors are bounded by fixed constants. Since $R_k\le K b_k^{128}$,
```math
 p(s_k)-p(P)\le C r^{-4}(1+\log(4/r))^{129}.
```
Use §9 for $r\le P/2$, and monotonicity at $\min(4,P/2)$ otherwise. The latter is even in mesh steps since $4\mid P$. Rounding down to even steps for fractional times gives, with a fixed change of constant and all $N\ge k_*$ chosen sufficiently large,
```math
 \log\operatorname{Tr} R^{\tau/a_N}\le
 C P^3\big[1+\tau^{-3}(1+\log^+(4/\tau))^{129}\big],
                 \qquad \tau\ge4a_N.                                               \tag{27}
```
Here $\log^+ x=\max(0,\log x)$. The exponent 129 is a coarse proof bound. At physical energy $E$ the number of positive transfer eigenvalues with $-a_N^{-1}\log r_i\le E$, counted with multiplicity, is at most $\exp(\tau E)$ times this trace. No lower bound on the first positive level follows.

### Rectangular boxes and a counting consequence

The estimate also controls auxiliary spatial boxes, always using $\beta_{N,P}$. For physical sides $u_j$ that are even multiples of $a_N$ between $4a_N$ and $P$, put $V=u_1u_2u_3$, and let $R_{\boldsymbol u}$ denote the transfer in this box normalized by its own norm. Write $x=\min(1,\tau,u_1,u_2,u_3)$ and suppose $\tau\ge4a_N$. For sufficiently large $N$ take $r$ by rounding $x$ down to an even multiple of $a_N$, so $x/2\le r\le x$. We have
```math
   0\le p(r,\boldsymbol u)-p(P,\boldsymbol u)\le p(r)-p(P)
```
by coordinate monotonicity. The identity of §9 with $p(P,\boldsymbol u)$ in the subtraction and $V$ in place of $P^3$ absorbs the longer normalized trace since $r\le P/2$. The preceding bound for $p(r)-p(P)$ yields
```math
       \log\operatorname{Tr}R_{\boldsymbol u}^{\tau/a_N}
          \le C V x^{-3}(1+\log(4/x))^{129}.                                     \tag{28}
```
This argument uses no represented history at the new aspect ratio.

For the original box take $V=P^3$, let $\mathcal N_{N,P}(E)$ be the number of levels at most $E\ge0$, and express all lengths and energies in the units fixed above. For $y=E/V$,
```math
 \limsup_{N\to\infty}\log\mathcal N_{N,P}(E)
   \le C V\left[1+y^{3/4}(1+\log(1+y))^{129/4}\right].                            \tag{29}
```
Indeed for $y$ bounded by a sufficiently large fixed constant use $\tau=1$. For larger $y$ take $\tau=y^{-1/4}(1+\log(1+y))^{129/4}\le1$. This is at least four steps eventually for each fixed $E,P$. Both $\tau E$ and the right side of (28) then satisfy the bound in (29).

### Why the bound survives spectral subsequences

For each fixed $P$, list the finite-energy levels $E_{j,N}$ in increasing order with multiplicity and pad by infinity if necessary. Every mesh sequence has a subsequence on which every entry converges in $[0,\infty]$. For fixed $\eta>0$ the short trace at $\eta/2$ is uniformly bounded on all sufficiently fine meshes by (27). Hence the number of entries $\le M$ is uniformly bounded at every fixed $M$. For $\operatorname{Re}z\ge\eta$ and fixed $l=0,1,2,\ldots$, the contribution of entries above $M$ to the $l$th derivative of the trace has modulus at most
```math
 C_{\eta,l} e^{-\eta M/4}\operatorname{Tr} R^{\eta/(2a_N)} .
```
Indeed $E^l e^{-\eta E/4}$ is bounded. Together these bounds give locally uniform convergence of the traces and their derivatives in the open right half-plane on that subsequence. The limiting finite levels have finite multiplicity, with no finite accumulation. Collapsing excited levels can still increase the ground multiplicity. Nothing in this observation identifies a limiting eigenbasis with a physical Hilbert space, or a lower threshold uniform in $P$.

### A gapless calibration through both limits

The free-scalar test in the accompanying paper can start already at positive mesh. Use the four-dimensional nearest-neighbor Gaussian action at $a_N$ and mass $c/P$, $c>0$, with periodic spatial box. Its normalized transfer has oscillator spacings
```math
 \omega_{p,N}=\frac{2}{a_N}\operatorname{arsinh}
  \left(\frac{a_N}{2}\sqrt{(c/P)^2+
                \sum_{j=1}^3\big(2a_N^{-1}\sin(a_Np_j/2)\big)^2}\right),
 \qquad p=2\pi n/P .
```
Here $n$ runs over the spatial momentum representatives with $|a_Np_j|\le\pi$, counting each representative once. To obtain this formula diagonalize the quadratic spatial form in a real orthonormal basis, then split the spatial energy equally across the two ends of a step. For each oscillator coordinate the kernel is proportional to $\exp[-A(x^2+y^2)+Bxy]$ with $2A/B=1+a_N^2 m_p^2/2$, where $m_p^2$ is the expression inside the square root. Its positive Gaussian top state has exponent $-q x^2$ with $q^2=A^2-B^2/4$. Dividing out that state gives a Gaussian transition with regression coefficient $B/(2(A+q))=e^{-a_N\omega_{p,N}}$. It acts triangularly on polynomials with the successive powers of this coefficient on the diagonal. Orthogonality and completeness of the Hermite basis give those transfer eigenvalues. Thus reflection positivity and vacuum simplicity hold at each fixed regulator.

Uniformly in the mesh, $\omega_{p,N}\ge c'(1+\|n\|_\infty)/P$ by the sine bound on the Brillouin zone and the positive minimum of $\operatorname{arsinh}(z)/z$ on a fixed bounded interval. It follows that
```math
 \log Z_{N,P}(\tau)=\sum_{j\ge1}\frac1j\sum_p e^{-j\tau\omega_{p,N}}
      \le C (P/\tau)^3\sum_{j\ge1}j^{-4}.
```
The shell of radius $l$ has size $O((1+l)^2)$ and $\sum_{l\ge0}(1+l)^2 e^{-x(1+l)}\le C x^{-3}$ for all $x>0$. The trace therefore passes even the stronger count test (24).

At each fixed $P$, the mesh limit of the periodic two-point function at fixed positive time separation $0<t<P$ is the sum over $n\in\mathbb Z^3$ of
```math
   \frac{e^{ip\cdot x}}{P^3}
       \frac{e^{-t m_p}+e^{-(P-t)m_p}}{2 m_p(1-e^{-P m_p})},
 \qquad m_p=\sqrt{|p|^2+(c/P)^2} .
```
This follows by solving the second-order lattice time recurrence, whose infinite-line Green function at the regulator is $a_N e^{-\omega_{p,N}|t|}/(2\sinh(a_N\omega_{p,N}))$, then periodizing and using the preceding shell bound. For fixed $t$ and $P\to\infty$, the second term and thermal correction to the first cost $O_{c,t}(P^{-2})$. The first vacuum term tends to the massless integral by Riemann sums, with the contribution $|p|<\delta$ bounded by $C_{c,t}(\delta^2+P^{-2})$ and an exponentially small large-momentum tail. This limiting field has positive spectral support arbitrarily near zero. The calculation uses an independent Gaussian model to test the inference from a state count. It says nothing adverse about the pure gauge theory.

## 11. Replay and independent challenges

The [check script](../checks/pressure.py) uses only Python's standard library. From the research directory run

~~~sh
python3 -IB checks/pressure.py
~~~

With the two original trees unpacked according to the [source instructions](../sources/README.md) also run

~~~sh
python3 -IB checks/pressure.py --sources tmp
~~~

The extra option `--prior PATH` checks the three earlier TeX articles if PATH is their local paper directory. The optional submission audit checked 67 Lean files against the supplied package manifests, checked the revision pins and verified that 33 cited line intervals exist. Its comparison of 27 paired native files removes comments, blank lines, leading and trailing spaces and axiom-report commands. It is a textual check only. An intact file, an upstream proof of the input and a proof of the mathematical implication here are three distinct claims. The present implication has no Lean formalization in this note.

The finite tests exercise these points.

* All 512 subsets of a nine-cell four-dimensional sample are merged in two orders. Cohomology over the two-element field distinguishes the three-cell boundary, where a two-dimensional obstruction is possible, from the four-cell boundary used for repair.
* An exact signed-cover sum with severe cancellation in three small clusters is evaluated directly and through 54 connected families. All 5,120 single-site deletion ratios are checked. Omitting the short-factor denominators would miss a relative error greater than the sum of absolute long weights.
* For a three-point alphabet and one through five copies, the maximum over all crossed ratios is evaluated exactly and the diagonal root bound checked with rational enclosures. The two-copy control violates the conclusion if the crossed cost is omitted.
* In three windows with correlated hidden bits and a three-symbol observation, the script sums over the hidden bits and previously integrated observations. It checks 819 exchanges in (20), including the normalization convention at six empty fibers. Keeping the original restrictions on both sides would fail 12 of these comparisons. This tests the relaxation in §7 in a finite model.
* A finite noncommutative Wilson integral uses the six permutations of three symbols in the faithful permutation representation, one spatial vertex with three loop edges, and $\beta=6\log 2$. Simultaneous conjugation gives 49 orbits. After a common step rescaling the exact transfer entries are integers. The script tests reversibility, trace monotonicity and convexity, and the absorption of the longer trace using rigorous positive-vector bounds on the Perron root at powers 2, 4 and 8. This is a check of the normalization and inequalities. The test concerns a finite group and a deliberately short spatial period.

For an independent proof review the following are useful discriminating questions.

1. Can the hypotheses in §2 be reconstructed on each named run, without substituting a witness from a different comparator or period? In particular the *Broad.paid* projection is needed on the matching run.
2. Does the field after repairing all other clusters give (11) with exactly the same short sum? Check boundary flags, nontrivial components of the group, signs, and long terms intersecting a cluster without taking one of its flags.
3. Can the image of two admissible samples in (20) be counted twice, or can a likelihood use data from both frozen choices? Test the geometry in the fixed tree coordinates, including observations that have already been held fixed.
4. Does (21) hold on the indicated good intersection even for tags shared by adjacent bonds? Repetition of fields on a null set requires the pointwise identities (3). An averaged comparison of conditional densities would not justify it.
5. Suppress (14) and try to deduce the shorter trace directly from a bound at $P$. For eigenvalues $1,n^{-1}$ with multiplicities $1,n^2$, the sum of squares is two but the first power sum is $1+n$. This tests the need for a genuine short-time comparison.

The remaining Yang–Mills requirement is control of the physical infrared. Equation (1) supplies only the ultraviolet state-count input for the specified construction histories.
