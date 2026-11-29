# Research source plan

Prepared 29 November 2026. Companion to `Research_Goals_Complete.md`.

This file supplies the descriptions, exact targets, binding definitions, resolution criteria and primary references. It is reference material for the goals, not another research task. Goal 00 stores the relevant section in each repository as `RESEARCH_PLAN.md`.

**Provenance:** These targets and source links are carried forward from the supplied research goals. This is a statement-and-scope plan, not a new verification that every problem remains open. Each executable goal requires a current status check. The extra primary-source checks in this revision concern only the conventions for mathematics 12 and 13. A lack of a found solution would not establish that nobody else is working on a problem.

The listed result folders are defaults for new work. Existing folders containing the same investigation should be preserved and linked instead. Setup only stores the plans/goals and indexes; it need not create empty research folders.

## Physics — nazeeh111/open-physics

**Research IDs:** P1–P6. The equations and quantifiers below are binding. A numerical observation, a restricted theorem and a full resolution have different statuses. Sources are inherited from the supplied plan; this revision is not a fresh status audit.

| ID | Research target | Default result folder |
| --- | --- | --- |
| [P1](#p1) | Sharp six-basis entropy bound in dimension five | `problems/mub-entropy-d5` |
| [P2](#p2) | Complementary correlations for a qubit and qutrit | `problems/cqc-2x3` |
| [P3](#p3) | Sharp locality dependence of quantum charging power | `problems/battery-locality` |
| [P4](#p4) | Universal saddle-center birth of cycler families | `problems/cycler-family-birth` |
| [P5](#p5) | Subcriticality in reduced rotating convection | `problems/rotating-convection-subcriticality` |
| [P6](#p6) | Sharp bandwidth bound for inverse wave imaging | `problems/inverse-source-bandwidth` |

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
