# What the neutron counts would have to prove

A spatial witness asks a yes-or-no question about a specified set of spin sites. On two legs the basic question is whether the state can be a classical mixture of independent quantum states on each leg. Inside one leg anything goes. This includes long singlets, critical states and arbitrary mixed states. The instrument uses no fitted interaction strengths for the response test below.

## From a pair of probes to a constraint on every explanation

Use spin one-half in units of $\hbar$. Fix a component and two sites and put
$D=(S_i-S_j)/\sqrt2,\ C=(S_i+S_j)/\sqrt2$.
The quantum Fisher information $F(X)$ uses the convention $4\,\mathrm{Var}(X)$ on pure states. For any product ensemble, let $p$ be the probability that $i$ and $j$ lie in one factor. For a particular pure component the two variances are equal on separate factors. Otherwise their difference is at most $1/2$ because $D^2\le I/2$. Convexity of $F$, concavity of the variance and $\langle D^2+C^2\rangle=1/2$ give

$$
p\ \ge\ 2\{F(D)/4-\mathrm{Var}(C)\}
\ \ge\ 2\{F(D)/4+\langle D^2\rangle\}-1.
$$

The same proof works with spatial averages and with an average over axes. For a **whole leg** split, replace the two site spins by any pair of Hermitian operators supported on opposite legs. The null requires $F(A-B)/4\le\mathrm{Var}(A+B)$. The fractional bound needs the indicated local normalization. Large Fisher information at one momentum alone does not exclude chains of unrestricted length.

For the trace divided by three, let $m$ be the averaged $\langle D^2\rangle$ and $g$ the averaged dot product. Then $m=1/4-g/3$. The singlet projector is $I/4-{\bf S}_i\cdot{\bf S}_j$. Its average $f=3m-1/2$ can exceed $1/2$ only on entangled reduced pairs, with maximum 1. Therefore $6m-2$ bounds from below both the fraction of entangled reduced pairs and the average probability of sharing a factor. The bound on reduced pairs needs all components or a justified reconstruction of their sum. This static test makes no equilibrium assumption.

## Measurement contract

The input describes *integrated*, nonnegative masses of a symmetrized dynamic structure factor per spin. Average over the chosen components first. For $N$ rungs the two modes are
$O_\pm(q)=\sum_j e^{iqj}(S_{j,A}\pm S_{j,B})/\sqrt{2N}$.
For a single chain use $\sum_j e^{iqj}S_j/\sqrt N$. Integrate over one reciprocal period with measure $dq/(2\pi)$, or use the normalized finite sum. Fold both signs of energy transfer into $|E|$ once and average over opposite wavevectors. Include static elastic weight. For equilibrium data with positive transfer measured in the usual unsymmetrized convention, include the detailed-balance factor $1+\exp(-E/k_BT)$ at $E>0$, counting the elastic line once. A calibrated instrument can instead put this conversion into the response bounds. The integrated per-axis total is exactly $1/4$ on a chain and $1/2$ across both ladder channels. Missing weight may go anywhere.

For a Gibbs state on the specified spin Hilbert space, the Lehmann sum for $F(D)/4$ is obtained from the second-moment measure by multiplying it by $\tanh^2(|E|/2k_BT)$. Indeed each transition has the ratio $[(p_i-p_j)/(p_i+p_j)]^2$ for thermal level populations $p_i,p_j$. A translation average makes the covariance and Fisher quadratic forms diagonal in momentum. For a ladder average both diagonals of offset $d$ ($B_{j+d}$ and $B_{j-d}$), which cancels parity cross terms. The coefficients of the symmetrized mass in the static difference moment are

| Geometry | Weight |
|---|---|
| chain, $d>0$ | $1-\cos(qd)$ |
| even ladder mode | $(1-\cos(qd))/2$ |
| odd ladder mode | $(1+\cos(qd))/2$ |

At $d=0$ the ladder probe uses the odd channel alone. Multiply these weights by $1+\tanh^2(|E|/2k_BT)$ for the filtered score. All coefficients are nonnegative. The code takes the minimum allowed coefficient in each cell, including extrema inside momentum intervals. For ladder parity separation the input must already represent the two stated modes or a bounded linear combination. Unmodeled geometry, a tensor $g$ factor, inequivalent ladders, absorption and nuclear or phonon leakage must be corrected or bounded. The code cannot certify these assumptions.

The response-derived Fisher bound concerns the full state generating the response. An unobserved quantum bath can purify a spin state. One cannot transfer this bound from the combined system to the reduced spin state on the basis of equilibrium alone. Use the filtered result for an effective spin-only thermal state or a separately justified identification of the degrees of freedom. Treat the static bound independently. A nonthermal state requires its own argument.

## What the solver verifies

Let $x_j\ge0$ denote true cell masses. Each observation obeys
$l_i\le \sum_j R_{ij}x_j+\sum_k B_{ik}z_k\le h_i$, with $|z_k|\le1$ and $R^-_{ij}\le R_{ij}\le R^+_{ij}$. The same $z_k$ can appear in any number of rows. For coherent odd and even amplitudes this scalar model is enlarged as described in [the interference check](interference.md). Response bounds can encode finite resolution, relative calibration, polarization leakage or efficiency. Allowing each response entry to vary independently enlarges any model with further correlations. Using the low response against the upper observed endpoint and the high response against the lower observed endpoint gives a conservative feasible set. The exact total mass, both signs of its equality, and the offset bounds are included. Use simultaneous intervals that cover every nuisance and every selected measurement. A number of standard errors without an error model is a sensitivity setting.

For $Ax\le b$ after shifting the offsets, the program minimizes $c^Tx$. A feasible vector and nonnegative multipliers $y$ with $c+A^Ty\ge0$ and $c^Tx=-b^Ty$ prove the optimum. Inconsistent inputs require a contradiction certificate $A^Ty\ge0$, $b^Ty<0$. No floating optimum is accepted. The verifier rebuilds the response and checks the rational equalities without simplex. The feasible vector is a completion of a relaxation. It need not be the spectrum of any quantum magnet. A nonpositive witness leaves the question open.

### File format

See [the mixing example](../examples/contrast.json) and [the uncalibrated example](../examples/unknown.json). Use strings for fractions and decimal inputs. The program rejects JSON floats in exact quantities.

- Use schema `qr-spectrum/1`, `geometry` chain or ladder, `components` axis or trace/3, and `normalization` symmetrized-per-spin. `temperature_upper_K` must be positive. Use `kind` measurement, fit, simulation or design and describe the source.
- `distances` are integer offsets in units of one translation. For a finite periodic specimen use offsets smaller than half the period for distinct undirected pairs. Offset zero is permitted only for rungs.
- Each cell has an identifier, a channel, an interval `q_pi` in units of $\pi$ within [0,2] and a lower bound on $|E|$ in meV. Cells must describe disjoint contributions. Provide one residual cell with `unseen` true per channel, full momentum support and zero minimum energy. It carries all remaining signal, including thermal tails, gaps, rejected bins and the elastic line.
- Each observation has `bounds`, the inclusive measurement interval, and `response` bounds for **every** cell. `offsets` are signed coefficients indexed by a common nuisance name. Zero response to a residual cell needs physical justification. For mixed parity responses the default allows full interference. Specify `coherence_cap` and `coherence_justification` together for a smaller physical bound. An unbounded additive background or an unconstrained scale can destroy a certificate.
- Output identifies both the artifact class and the decision. For each offset the static and filtered scores, the fraction in a common factor, and where possible the fraction of entangled reduced pairs are separate quantities. The minimum energy of a nominal bin after smearing is not a lower bound on the transition energy unless migration has been bounded.

## Prior work and distinction

The Fisher/variance comparison uses standard convexity and the logic of [Gessner, Pezzè and Smerzi](https://arxiv.org/abs/1608.02421). Neutron determination of thermal Fisher information follows [Hauke et al.](https://doi.org/10.1038/nphys3700) and [Scheie et al.](https://arxiv.org/abs/2409.15249). [Scheie et al.'s spatial study](https://arxiv.org/abs/2306.11723) reconstructs correlations at distance. [Yan et al.](https://arxiv.org/abs/2612.37741) use symmetries to sharpen consecutive-depth inference. The target here is an exclusion over all partitions with prescribed spatial restrictions and auditable missing mass. A correlation decay length, a lower bound on a common factor and two-spin concurrence answer different questions.

### Dynamical versus static inputs

Set the required `state` to `spin-gibbs` for the thermal Fisher test or `static-only` for full component averages without a temperature assumption. In static-only mode specify the positive temperature ceiling as metadata. It cannot affect the static objective. The exact count variant and the gain-independent parity variant have their own [input examples and assumptions](experiments.md). A report is bound to the canonical JSON of its source. See [alternating grids and signed harmonics](grids.md) for the two extra signed probes in each thermal report.

For a ladder with all three components, let $m_+,m_-$ be the even and odd measures for the trace divided by three. The mean leg dot product is $3\int\cos q\,(dm_++dm_-)/2$ and the mean rung dot product is $3\int(dm_+-dm_-)/2$. Consequently the software bounds from above the leg value plus $r/2$ times the rung value for two fixed choices of $r$. Each uses the same response intervals as the pair probes. The [shape test](geometry.md) is enabled only for explicitly declared `periodic_columns` of even length at least 16, or the value "bulk" for the bulk limit. Omitting this declaration suppresses the shape result. See the [positive static measurement and short-ring counterexample](static.md). If a dimer matching is artificially indexed as two rows, only the offset-zero pair statistic is intended to have geometric meaning.
