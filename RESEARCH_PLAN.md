# Research source plan

Prepared 29 November 2026. Companion to `Research_Goals_Complete.md`.

This file supplies the descriptions, exact targets, binding definitions, resolution criteria and primary references. It is reference material for the goals, not another research task. Goal 00 stores the relevant section in each repository as `RESEARCH_PLAN.md`.

**Provenance:** These targets and source links are carried forward from the supplied research goals. This is a statement-and-scope plan, not a new verification that every problem remains open. Each executable goal requires a current status check. The extra primary-source checks in this revision concern only the conventions for mathematics 12 and 13. A lack of a found solution would not establish that nobody else is working on a problem.

The listed result folders are defaults for new work. Existing folders containing the same investigation should be preserved and linked instead. Setup only stores the plans/goals and indexes; it need not create empty research folders.

## Physics — nazeeh111/open-physics

**Research IDs:** P1–P12. The equations and quantifiers below are binding. A numerical observation, a restricted theorem and a full resolution have different statuses. Sources are inherited from the supplied plan; this revision is not a fresh status audit.

| ID | Research target | Default result folder |
| --- | --- | --- |
| [P1](#p1) | Sharp six-basis entropy bound in dimension five | `problems/mub-entropy-d5` |
| [P2](#p2) | Complementary correlations for a qubit and qutrit | `problems/cqc-2x3` |
| [P3](#p3) | Sharp locality dependence of quantum charging power | `problems/battery-locality` |
| [P4](#p4) | Universal saddle-center birth of cycler families | `problems/cycler-family-birth` |
| [P5](#p5) | Subcriticality in reduced rotating convection | `problems/rotating-convection-subcriticality` |
| [P6](#p6) | Sharp bandwidth bound for inverse wave imaging | `problems/inverse-source-bandwidth` |
| [P7](#p7) | Full rank of quantum-walk average mixing | `problems/quantum-walk-average-mixing` |
| [P8](#p8) | Universal qubit frustration-freeness cutoff | `problems/qubit-frustration-free-cutoff` |
| [P9](#p9) | Existence of an eleven-qubit code of dimension 33 and distance at least three | `problems/eleven-qubit-distance-three-code` |
| [P10](#p10) | Quantum capacity of the symmetric platypus channel | `problems/symmetric-platypus-capacity` |
| [P11](#p11) | Strong Holevo additivity for qutrit-to-qubit channels | `problems/qutrit-qubit-holevo-additivity` |
| [P12](#p12) | Yang–Mills existence and mass gap | `problems/yang-mills-existence-mass-gap` |

<a id="p1"></a>

### P1. Sharp six-basis entropy bound in dimension five

**Result folder:** `problems/mub-entropy-d5`.

**Question.** For every density matrix $\rho$ on $\mathbb C^5$, is the sum of Shannon entropies over the following six mutually unbiased bases at least

```math
V_5=6+5h_2\!\left(\frac{5+\sqrt5}{10}\right)?
```


**Exact bases.** Let $\omega=e^{2\pi i/5}$, $F_{xy}=\omega^{xy}/\sqrt5$, and $D_{xx}=\omega^{x^2}$, with $x,y\in\{0,1,2,3,4\}$. The bases are the computational basis and the columns of $D^aF$ for $a=0,\ldots,4$. For a basis $B=(b_j)$,

```math
p_B(j)=\langle b_j|\rho|b_j\rangle,\quad
H(B|\rho)=-\sum_jp_B(j)\log_2p_B(j),\quad
h_2(p)=-p\log_2p-(1-p)\log_2(1-p),
```

with $0\log0=0$.

**Resolution.** A universal bound or an explicit legal density matrix with rigorously certified strict violation settles the target. The state $(|0\rangle-|1\rangle)/\sqrt2$ attains the candidate value identified in the supplied plan and is the baseline. A two-component theorem, local minimum or numerical search does not establish the global bound. The linked dimension-four work is related evidence, not a solution of the dimension-five question.

**Sources:** [Open Quantum Problems PN4](https://openquantumproblems.com/np/PN4); [original entropy paper](https://arxiv.org/abs/1701.04304); [related dimension-four research record](https://github.com/jpbruneton/open_quantum_problems/tree/main/research/entries/complete-mub-entropy-ququart).

<a id="p2"></a>

### P2. Complementary correlations for a qubit and qutrit

**Result folder:** `problems/cqc-2x3`.

**Question.** For every density matrix $\rho_{AB}$ on $\mathbb C^2\otimes\mathbb C^3$, and every pair of local mutually unbiased orthonormal projective bases $Q_A,R_A$ and $Q_B,R_B$, is

```math
I(Q_A:Q_B)+I(R_A:R_B)
\le S(\rho_A)+S(\rho_B)-S(\rho_{AB})?
```


**Definitions.** The left-hand quantities are classical mutual informations of the respective joint measurement outcomes. The right-hand terms are von Neumann entropies. All logarithms use base 2. Mutual unbiasedness is required within each subsystem's pair; the quantifier includes all mixed and entangled states and all legal basis pairs.

**Resolution.** A universal proof or a rigorous strict violation settles the question. A computational counterexample must certify positivity, trace one, valid basis and MUB conditions, and error bounds for the entropy comparison. Product states or a selected state family do not exhaust the target.

**Sources:** [Original CQC paper](https://arxiv.org/abs/1404.6496); [later discussion, Section 11](https://arxiv.org/html/2608.14806v2#S11); [Open Quantum Problems PN5](https://openquantumproblems.com/np/PN5).

<a id="p3"></a>

### P3. Sharp locality dependence of quantum charging power

**Result folder:** `problems/battery-locality`.

**Question.** Determine the asymptotically sharp growth of

```math
F(k)=\sup\frac{\|[H_B,H_C]\|}
{k_C^{\mathrm{eff}}\,g_B\,\|H_C\|}
```

in the cited finite-qubit battery model.

**Exact instance class.** For any finite number of battery qubits,

```math
H_B=\sum_Xh_X,\quad |X|\le k,\quad
g_B=\max_i\sum_{X\ni i}\|h_X\|.
```

The battery terms are Hermitian. Extend $H_B$ by the identity on arbitrary finite-dimensional auxiliaries. Write $H_C=\sum_Yc_Y$ with Hermitian charging terms, where a term may involve both battery and auxiliary degrees of freedom; $k_C^{\mathrm{eff}}$ is the maximum number of battery sites touched by one charging term. Both interaction decompositions belong to the instance. The supremum ranges over all admissible finite sizes and nonzero denominators. Every norm is the operator norm.

**Resolution.** The supplied plan carries forward an $\Omega(\sqrt{k})$ construction and an $O(k)$ universal upper bound. Closing the gap requires a universal upper bound and a matching family establishing the sharp asymptotic order; it need not be a pure power. Replacing $\|H_C\|$ by $\sum_Y\|c_Y\|$ changes the problem. Improving only one bound is partial. The commutator-norm question is distinct from attainability under a ground-state or other initial-state restriction.

**Sources:** [Mathew, specified model](https://arxiv.org/html/2609.06104v1); [Open Quantum Problems PO4](https://openquantumproblems.com/np/PO4); [related later work](https://arxiv.org/abs/2610.28614).

<a id="p4"></a>

### P4. Universal saddle-center birth of cycler families

**Result folder:** `problems/cycler-family-birth`.

**Question.** Does every existing symmetric $(k_1,k_2)$ ballistic prograde cycler family in the planar circular restricted three-body problem arise at its maximal Jacobi constant through a saddle-center bifurcation of the return map, as conjectured by Ross–Roberts-Tsoukkas?

**Exact dynamical model.** The primary masses are $1-\mu$ and $\mu$ at $(-\mu,0)$ and $(1-\mu,0)$, with $0<\mu\le1/2$. With $r_i$ the distance to primary $i$,

```math
\Omega=\frac{x^2+y^2}{2}+\frac{1-\mu}{r_1}+\frac{\mu}{r_2},\qquad
\ddot x-2\dot y=\Omega_x,\quad
\ddot y+2\dot x=\Omega_y,\qquad
C=2\Omega-\dot x^2-\dot y^2.
```

The reversible symmetry is $(x,y,\dot x,\dot y,t)\mapsto(x,-y,-\dot x,\dot y,-t)$. The source's temporary-capture definition, section crossings and counts $k_1,k_2\ge1$ define the family class. Family identity and maximal continuation must be stated consistently with that source; endpoint existence and nondegeneracy are conclusions to establish, not extra assumptions.

**Resolution.** A universal theorem or a rigorously certified exceptional family settles the conjecture. A generic fold theorem alone does not show that every family satisfies its hypotheses. Exceptional mass ratios, collisions, escape and other endpoint behavior must be covered where relevant to the claimed scope. A finite parameter scan or fold in a projection does not prove a global maximum or universal birth.

**Baseline and evidence.** The published Earth–Moon $(3,3)$ orbit is the first comparison case; its initial state needs refinement before interpreting return-map or stability quantities. A rigorous family result on a nontrivial restricted domain is partial. Numerical proof steps require replayable bounds for integration, periodicity and the asserted bifurcation/family properties. Planar linear, vertical linear and nonlinear orbital stability are distinct claims.

**Sources:** [Original cycler paper, specified version](https://arxiv.org/html/2606.29189v3); [journal record](https://doi.org/10.1103/6jy8-bls1).

<a id="p5"></a>

### P5. Subcriticality in reduced rotating convection

**Result folder:** `problems/rotating-convection-subcriticality`.

**Question.** Can global attraction to conduction fail below the first linear instability in the exact infinite-Prandtl reduced model of rapidly rotating internally heated convection studied by Zhang, Arslan, Maffei and Jackson?

**Exact model.** Use the source's admissible parameter regime, uniform heating and horizontally periodic layer. The reduced Rayleigh number is $R_r=R E^{4/3}$. The equations are

```math
\begin{aligned}
\psi_Z&=R_r\theta+\Delta_h w, &-w_Z&=\Delta_h\zeta, &\zeta&=\Delta_h\psi,\\
\theta_t+J(\psi,\theta)+w\Theta_Z&=\Delta_h\theta,\\
E^{-2/3}\Theta_t+\partial_Z\overline{w\theta}&=\Theta_{ZZ}+1.
\end{aligned}
```

Here $\Delta_h$ is the horizontal Laplacian, $J(f,g)=f_xg_y-f_yg_x$, and the overbar is horizontal averaging. The fields $w,\zeta,\psi,\theta$ have zero horizontal mean. At $Z=0,1$, impose

```math
w=\zeta_Z=\psi_Z=\theta=\Theta=0.
```

Retain $E$ and the horizontal periods $E^{-1/3}L_x,E^{-1/3}L_y$. The conduction solution is $\Theta_c=Z(1-Z)/2$, with $w=\psi=\zeta=\theta=0$.

**Exact quantifiers.** Let $R_{\mathrm{lin}}(E)$ be the first stationary or oscillatory linear-instability threshold, minimized over all nonzero horizontal wavenumbers. Does there exist an admissible $E$, a periodic domain and $0<R_r<R_{\mathrm{lin}}(E)$ for which some admissible global regular finite-energy solution fails to satisfy both $\theta\to0$ and $\Theta-\Theta_c\to0$ in $L^2$? The theorem must specify its regularity and parameter class.

**Resolution.** A rigorous nonconducting steady solution, time-periodic solution or other nonconvergent trajectory with explicit parameters gives a positive answer. Even an unstable invariant solution refutes global attraction; it does not establish a stable convective attractor. A negative answer requires global attraction for all admissible periods and parameters below the stated threshold. A restricted theorem or stronger sufficient stability bound is partial.

**Baseline and certification.** The supplied plan identifies a sufficient nonlinear bound near $R_r=5.82$ and a numerical stationary-onset minimum near $71.75$. The latter is not already a certified first temporal instability threshold: oscillatory modes must also be excluded for a subcriticality claim. A box-specific threshold can exceed the all-wavenumber minimum and cannot replace it. The mean-temperature time scale is binding. Failure of an energy inequality, transient growth or a finite-mode numerical branch is not a PDE proof. Numerical certificates must control omitted modes, discretization and rounding; an exact invariant reduction needs proof. Conclusions concern this reduced model unless separately transferred to the full fluid equations.

**Sources:** [Journal article](https://doi.org/10.1017/jfm.2026.12186); [full model, specified version](https://arxiv.org/html/2604.01380v2).

<a id="p6"></a>

### P6. Sharp bandwidth bound for inverse wave imaging

**Source links:** <https://doi.org/10.1088/2399-6528/aad16b> · <https://arxiv.org/abs/1803.05008>

```text
/goal Prove or refute Conjecture 1 of Karamehmedovic, "Explicit tight bounds on the stably recoverable information for the inverse source problem": https://doi.org/10.1088/2399-6528/aad16b (preprint https://arxiv.org/abs/1803.05008).

For all real 0<x<=z, let S_m(x,z)=(J_m(z)^2+Y_m(z)^2)*(J_m(x)^2-J_(m-1)(x)*J_(m+1)(x)), with m a nonnegative integer and J,Y the ordinary Bessel functions. Let y_(m,1) denote the first positive zero of Y_m. Determine whether S_m(x,z)>S_(m+1)(x,z) whenever x<=y_(m,1). This is the source's angular-mode singular-value bandwidth upper bound, since x=kR0, z=kR and the first positive Y zeros increase with order. Verify the equivalence and normalization against the original paper. Do not replace the near-field operator by the far-field model or restrict to equal radii.

Recheck the literature, LeftToSolve and public proof records before starting. Reproduce the source's spectrum and use Bessel recurrence identities, integral representations, order/argument inequalities and certified numerics as appropriate. A universal strict inequality or a rigorously certified admissible violation resolves the claim; numerical sampling and restricted bounds alone do not. For a counterexample, certify both the zero condition and the inequality using rigorous error bounds, including equality if claimed.

Work in nazeeh111/open-physics under problems/inverse-source-bandwidth. Independently verify the result, pursue Lean 4/mathlib with compatible Physlib definitions where useful, and report the exact formalization scope. For a resolution, write a referenced LaTeX research paper and compile its PDF. Preserve reproducible evidence, actual human/AI contributions, and any remaining gaps; update the source plan and index, commit and push, and link verified results from nazeeh111.github.io. Stop at resolution, prior resolution, budget limit or exhaustion of credible approaches; label partial work accurately.
```

<a id="p7"></a>

### P7. Full rank of quantum-walk average mixing

**Result folder:** `problems/quantum-walk-average-mixing`.

**Question.** For every finite simple primitive distance-regular graph on $n\ge3$ vertices, does the infinite-time average mixing matrix of its adjacency-driven continuous-time quantum walk have ordinary rank $n$?

**Definitions.** For adjacency matrix $A$, let $E_r$ be the orthogonal projector onto the eigenspace for its $r$-th distinct eigenvalue. With $\circ$ denoting entrywise multiplication, the Cesàro average is

```math
\overline M=\lim_{T\to\infty}\frac1T\int_0^T
e^{itA}\circ e^{-itA}\,dt=\sum_r E_r\circ E_r.
```

Primitivity requires connectivity of every distance-$i$ graph for $1\le i\le\operatorname{diam}(G)$. The size condition excludes $K_2$.

**Resolution.** A universal nonsingularity theorem or an actual graph satisfying the hypotheses with a certified nonzero kernel vector settles the question. A parameter array alone requires a proof of graph realizability.

**Sources:** [Coutinho–Guo, preprint Problem 4.1](https://arxiv.org/html/2404.02236v1) · [published Problem 4.2](https://doi.org/10.1515/spma-2024-0025).

<a id="p8"></a>

### P8. Universal qubit frustration-freeness cutoff

**Result folder:** `problems/qubit-frustration-free-cutoff`.

**Question.** Find an explicit integer $L_0\ge2$ such that, for every admissible pair of interactions, $\ker H_{L_0}\ne\{0\}$ implies $\ker H_L\ne\{0\}$ for every integer $L\ge2$.

**Exact model.** Each site of an open $L\times L$ square lattice carries a qubit. Fix two positive semidefinite Hermitian matrices $h_h,h_v\in M_4(\mathbb C)$, each with minimum eigenvalue zero. The Hamiltonian is

```math
H_L=\sum_{(u,v)\text{ horizontal}} h_h^{(u,v)}
   +\sum_{(u,v)\text{ vertical}} h_v^{(u,v)}.
```

Each edge of the indicated type carries the same translated two-site operator, with a consistent ordering of the sites. Complex entries, degeneracies and zero interactions are allowed.

**Resolution.** Give a numerical cutoff or an explicit integer expression independent of both interactions, with a proof of the implication for the entire model. A nonconstructive existence proof or an algorithm for each fixed lattice size leaves the explicit uniform bound open.

**Source:** [Shiraishi, Supplement I.3](https://arxiv.org/html/2611.07337v1).

<a id="p9"></a>

### P9. Existence of an eleven-qubit code of dimension 33 and distance at least three

**Result folder:** `problems/eleven-qubit-distance-three-code`.

**Question.** Does an unassisted complex quantum code $((11,33,3))_2$ exist?

**Exact conditions.** On $(\mathbb C^2)^{\otimes11}$ seek an orthogonal projector $P=P^\dagger=P^2$ with $\operatorname{Tr}P=33$ satisfying

```math
PEP=\frac{\operatorname{Tr}(PE)}{33}\,P
```

for every Pauli string $E\in\{I,X,Y,Z\}^{\otimes11}$ of weight one or two. These 528 conditions express exact correction of an arbitrary error on one unknown qubit. Degenerate codes and arbitrary complex subspaces are admissible.

**Resolution.** An exact construction must certify the rank and all the compression identities. Nonexistence requires excluding the entire class of projectors. Exclusions limited to stabilizer or codeword-stabilized constructions give restricted results.

**Sources:** [Quantum information and quantum computing problem record](https://qiqc-op.com/problem/op_0ace432292929e70/) · [eleven-qubit bounds, Table 1](https://arxiv.org/abs/2603.19901) · [Rigby–Olivier–Jarvis](https://arxiv.org/abs/1907.04537).

<a id="p10"></a>

### P10. Quantum capacity of the symmetric platypus channel

**Result folder:** `problems/symmetric-platypus-capacity`.

**Question.** Determine the exact unassisted quantum capacity of the channel $\mathcal N$ with input and output $A=B=\mathbb C^3$ and environment $E=\mathbb C^2$.

**Exact channel.** In $B\otimes E$ order the defining isometry is

```math
V|0\rangle=(|00\rangle+|11\rangle)/\sqrt2,\qquad
V|1\rangle=|20\rangle,\qquad V|2\rangle=|21\rangle.
```

Write $\mathcal N(\rho)=\operatorname{Tr}_E(V\rho V^\dagger)$ and $\mathcal N^c(\rho)=\operatorname{Tr}_B(V\rho V^\dagger)$. For each $m$, maximize over all density operators on $A^{\otimes m}$, using von Neumann entropy in bits with $0\log 0=0$:

```math
q_m=\max_\rho\left[S(\mathcal N^{\otimes m}(\rho))-
 S((\mathcal N^c)^{\otimes m}(\rho))\right],\qquad
Q(\mathcal N)=\sup_{m\ge1}q_m/m.
```

**Resolution.** The supplied target gives $q_1=\log_2((1+\sqrt5)/2)$ and $q_2=2q_1$. Showing $q_m\le m q_1$ for every $m$ establishes $Q(\mathcal N)=q_1$. A certified input exceeding $m q_1$ for any $m\ge3$ refutes that equality. Determining the capacity in that case requires matching achievable and converse bounds for the same channel.

**Sources:** [Quantum information and quantum computing problem record](https://qiqc-op.com/problem/op_dfb4aa012543d43a/) · [platypus channels, §§3–7](https://arxiv.org/abs/2202.08380v2).

<a id="p11"></a>

### P11. Strong Holevo additivity for qutrit-to-qubit channels

**Result folder:** `problems/qutrit-qubit-holevo-additivity`.

**Question.** For every complex-linear completely positive trace-preserving map $\Phi:M_3(\mathbb C)\to M_2(\mathbb C)$ and every such map $\Omega:M_d(\mathbb C)\to M_e(\mathbb C)$ with finite $d,e\ge1$, does $\chi(\Phi\otimes\Omega)=\chi(\Phi)+\chi(\Omega)$ hold?

**Definition.** For von Neumann entropy $S$ in bits, define

```math
\chi(\Lambda)=\sup_{\{p_i,\rho_i\}}
\left[S\!\left(\sum_i p_i\Lambda(\rho_i)\right)
-\sum_i p_i S(\Lambda(\rho_i))\right].
```

The supremum ranges over all finite ensembles of positive semidefinite trace-one inputs, with $p_i\ge0$ and $\sum_i p_i=1$. Joint inputs for the product channel may be entangled. The output dimension of $\Phi$ imposes no requirement of a two-dimensional environment.

**Resolution.** A proof must cover arbitrary Kraus ranks and all finite-dimensional partners. A counterexample can be certified by giving explicit channels and a joint ensemble whose Holevo information strictly exceeds the sum of rigorous global upper bounds for the individual Holevo quantities.

**Sources:** [Wu, Lemma 5.1, Theorem 5.2 and §6](https://arxiv.org/abs/2610.40585) · [accompanying repository](https://github.com/pxwu24/additivity-of-classical-communication) · [related environment-dimension result](https://arxiv.org/abs/2611.40180).

<a id="p12"></a>

### P12. Yang–Mills existence and mass gap

**Result folder:** `problems/yang-mills-existence-mass-gap`.

**Question.** For every compact simple gauge group $G$, establish a nontrivial pure quantum Yang–Mills theory on $\mathbb R^4$ satisfying the axioms in the Clay problem statement and exhibiting a finite positive mass threshold.

**Exact scope.** The same continuum theory must realize the Yang–Mills local observables and their specified short-distance behavior. Normalize the vacuum energy to zero. For the physical Hamiltonian $H$ in the vacuum sector, the gap condition requires a $\Delta>0$ such that

```math
\operatorname{spec}(H)\cap(0,\Delta)=\varnothing.
```

**Resolution.** Establish existence and the spectral gap together for every group in the stated class. A construction through lattice or finite-volume approximations must establish the axioms in the limiting theory and retain a positive gap for its full physical spectrum in fixed physical units.

**Source:** [Jaffe–Witten, Clay Mathematics Institute problem statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

**Research record (December 2, 2026).** [Bare holonomy separation theorem, periodic-sheet example, and physical-time test](problems/yang-mills-existence-mass-gap/README.md). Partial lattice results. The continuum existence and mass-gap target remains open.

**Follow-up.** [Conditional graph laws, physical-time blocks and the rank-one bare graph reconstruction](problems/yang-mills-existence-mass-gap/paper/thin-graph-laws.pdf). The [variance criterion](problems/yang-mills-existence-mass-gap/wall-variance.md) identifies the missing uniform estimate for the Wilson continuum trajectory.

**Further partial result.** [SU(2) action fluctuations and Wilson update filters](problems/yang-mills-existence-mass-gap/paper/sweep-spectrum.pdf). A conditional white-noise component separates from the scalar field on the refining unit torus. The physical spectrum of the remaining field and the full four-dimensional mass gap remain open.

**December 3 follow-up.** [Positive-time layer estimate](problems/yang-mills-existence-mass-gap/paper/sweep-spectrum.pdf) and [exact spectral controls](problems/yang-mills-existence-mass-gap/spectral_control.py). The uniform decay obtained from susceptibility and reflection positivity is algebraic. The physical gap remains open.

**Wilson action variance.** [Sharp lower coefficient and white-noise limit](problems/yang-mills-existence-mass-gap/paper/ward-action.pdf). The scalar action loses propagation at the stated normalization along heat-capacity saturation sequences. The full physical spectrum is open.

**Continuum trace.** [Invariant-mass bounds](problems/yang-mills-existence-mass-gap/paper/trace-spectrum.pdf) from the pinned construction and positive tensor spectral representation. The absence of a massless trace pole leaves open continuous weight near zero and the gap of the full vacuum sector.

**Full-spectrum reduction.** [Cubic averages on an open momentum band](problems/yang-mills-existence-mass-gap/paper/cubic-gap.pdf) and transfer of an exact mixed spectral exclusion to the selected phase. The required strict energy margin remains unproved.

**Physical time and Wilson updates.** The [fixed-parity propagation and bridge estimates](problems/yang-mills-existence-mass-gap/paper/cubic-gap.pdf) sharpen the sufficient decay rate and identify a conditional-variance obstruction. [SU(2) trials and reproducible data](problems/yang-mills-existence-mass-gap/sweep_test/) test individual probes on small tori. A strict bound for the physical generating probes after cutoff removal remains open.

**Local periodic test.** [Selected-phase correlation formula](problems/yang-mills-existence-mass-gap/paper/phase-threshold.pdf) reduces the full threshold to one growing-separation statistic on a matching diagonal of periodic lattices. [Physical-time measurements](problems/yang-mills-existence-mass-gap/sweep_test/physical/) check its finite-box ingredients. The required exponential Wilson estimate stays open.

**Anisotropic transfer gap.** [Temporal blocking, continuum-time gap and square-tube obstruction](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf). The positive gap and finite-energy witness hold in an interacting model after temporal refinement and spatial volume exhaustion. Spatial continuum removal and a bound in the designated four-dimensional phase remain open.

**Weak-coupling replica test.** The [raw-swap and tree-gauge estimates](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf) quantify why direct link exchanges cease to separate local faces as β grows. A small action cost for gauge-aligned switches at physical distances is open.

**Repeated aligned exchanges.** A [finite-volume winding observable](problems/yang-mills-existence-mass-gap/paper/slab-transfer.pdf) has subexponential relaxation for updates consisting solely of aligned residual exchanges, even though their acceptance tends to one at weak coupling. The physical Hamiltonian gap on the continuum trajectory remains open.
