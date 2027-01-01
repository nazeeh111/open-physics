# What the evidence supports

These six manuscripts propose mathematical arguments for review. The central open case is a three-dimensional, fixed-cell material outside the classes ruled out here. No sample has been fabricated, no new phase has been identified and no experiment here demonstrates a self-correcting qubit at growing size.

## How to evaluate the claim

Let the side of a periodic box be $L$. Keep the microscopic cell, local dimension, interaction range, norm and incidence bounded as the box grows. Fix the inverse temperature $\beta$ and the local attempt rates before taking this limit. Prepare one half of a Bell pair in the material. No feedback, syndrome extraction or fresh supplies enter during storage. Decode once. The Bell overlap is the probability of passing a projection onto the original two-qubit state. The unused half is a reference that no storage or decoding operation may touch.

A separable state can pass with probability at most $1/2$. A single surviving observable does not certify this benchmark. For a time-independent Markov evolution, the [accuracy theorem](paper/criterion.pdf) shows why any fixed gap above this threshold for stretched exponential time would have implications for high-accuracy qubit storage at a shorter stretched exponential time. The new encoder and recovery need not coincide with the original pair.

## The arguments that carry the most weight

| Manuscript | Step to check first | Boundary of the conclusion |
| --- | --- | --- |
| [Screening](paper/screening.tex) | Theorem 1 bounds distance to one measure-and-prepare channel uniformly over inputs. Check how the accessible logical operations leave an abelian algebra, how two paths exchange thermal defects, then how the reference is retained in the channel argument. The section on periodic defect moves gives a second algebraic route. | Translates of the fixed templates must commute. Coefficients and local energies can vary. The proof needs the stated lower bound on thermal noise. It permits slow classical order and does not give a general bound for strongly noncommuting materials. |
| [Perturbations in the screening paper](paper/screening.pdf) | Check the positivity of the thermal expansion, the disjoint cuts on the remaining strip, the comparison of reference-dependent norms and the conversion to a single output channel. | There is a fixed local strength threshold at each fixed temperature. It depends on temperature. The bath must meet the comparison in the paper or the specified fully resolved hypothesis. Stationarity by itself is insufficient. |
| [Two-copy criterion](paper/criterion.tex) | The erased copy is inaccessible to recovery. Inspect both directions of the time bounds, the discounted loss equation for a nonreversible generator, and the conversion to an isometric two-vector code. | The stationary state must have full rank. Scaling statements include the size dependence of its least eigenvalue. The test is variational and can be computationally expensive. The common-code theorem budgets a sum of perturbation norms and counts each fault location on every visit. |
| [Equilibrium](paper/equilibrium.tex) | The variational argument forces local diagonal coordinates in large boxes. Periodicity transports these to a torus with a residual set of bounded thickness. Verify the planar reduction and the complete auxiliary bath. | The variational basis has fixed propagation radius. Arbitrary classical correlations are allowed. This does not cover arbitrary dissipative preparation using discarded auxiliary spins. The planar step imports Theorem A, Eq. (7), and Proposition 2.4 of [Douglas and Mghirbi](https://arxiv.org/pdf/2612.34269). |
| [Thermal domains](paper/domains.tex) | Separate the conditional theorem using a supplied decoder from the classical periodic selectors. The field theorem addresses a particular plane and a specified choice of strictly positive periodic rates. | A selected pattern is a classical variable. Reversal of a plane need not prevent every possible readout. The fixed temperature and a joint low-temperature, large-volume limit make different predictions. |
| [Thermal preparation](paper/hierarchy.tex) | Verify both lift identities, local generation, and contraction on realizable syndromes. Then check positivity, the sampling chain and the local polar corrections in the coherent decoder. | The hierarchy, maps, bounds and a description of the perturbed Hamiltonian are inputs. The welded example imports the geometry and homology of [Hayden, Part I](https://arxiv.org/pdf/2611.21749). Active polynomial preparation at inverse-polynomial accuracy may be costly. Storage alone is passive. |
| [Cooling](paper/cooling.tex) | Check the incident penalty convention, the full-rank branch of the four-qubit upper bound, and the exact correction for all syndromes. | The exponent $2/3$ concerns cooling at fixed size with the stated commuting Pauli penalties. It does not optimize all noncommuting four-qubit Hamiltonians. Perfect bath resolution of vanishing transition splittings is a different limit from uniformly local physical noise. |

## Attempts to break the conclusions

**A better readout for the slower ring.** The majority score cannot be used as an upper bound. Under the specified bath the single-site phase flips commute as superoperators with the remaining dynamics. Their uniform average is a complete measurement. Every decoder's conditional scores therefore sum to at most half the number of error strings. Complementary strings have a common probability product. This gives the bound $1/2+(3e^{-t}-e^{-3t})/4$ for any four-site ring encoder and decoder. The numerical margin at time 40 is smaller than double precision near one half. [Proof](paper/criterion.pdf#page=21) · [Finite algebra in Lean](formal/Dephasing.lean) · [Rational checks](tests/verify.py)

**A hidden reference-size factor.** An early perturbation calculation used the qubit normalization on a general reference. The corrected mixture uses the identity divided by the actual reference dimension. [Regression tests](src/reference.py) include reference dimensions two through five and several thermal components. This correction matters for the full channel statement.

**Ground states versus thermal entropy.** In the seven-bit controller, a different sector carries enough entropy to defeat the target pattern at sufficiently low fixed positive temperature. The reinforced 46-bit version leaves few exceptional sites on a high sheet. The [integer calculation](src/pins.py) has 797 states and 12,752 transitions. It gives $24L-144$ exceptional sites and cost $34L+120$ for the specified sizes. Those costs grow linearly while a uniform field acts on $L^2$ sites.

**The sheet under thermal dynamics.** The [field calculation](runs/reversal.json) processes 858,069,226 fast updates and 49,305 retained slow events across audit, pilot and paired runs. There are 98,737 direct local checks. At side 1,024 the fractions on the target sheet at time 192 are 0.930812, 0.229959 and 0.044161 under fields 0, 0.125 and 0.25. The rate ratio is ten million. This is one coupled triple at the largest size. At size 256 the middle field still leaves a majority in all three runs. The analytic proof chooses rates and times depending on field and temperature. These data supply neither an asymptotic proof nor a confidence interval. [Protocol](notes/reversal-protocol.md)

**Measuring a syndrome during preparation.** Syndrome amplitudes may be coherent. The six-spin test compares 2,048 conditional columns against direct matrices. Its normalized thermal reconstruction has relative error below $5.6\times10^{-15}$. Omitting the polar correction changes the normalized state by about 0.00234 in Frobenius norm. Measuring the auxiliary signs discards off-diagonal terms of Frobenius norm about 0.00308 in a separate reload test. Coherent reloading reduces that error below $1.1\times10^{-16}$. These are different tests, both at finite size. [Implementation](src/polymer.py) · [Results](runs/polymer.json)

**Perfect frequency resolution.** With generic splittings and exactly resolved transitions, individual jumps can reveal the energy state. That prescription can give a rapid loss of entanglement in every dimension. Resolving exponentially close frequencies may require observation times that grow with size. The papers also analyze specified coherent thermal jumps. No reservoir for a particular solid has been derived.

## Physical cost of the finite device

At $\beta J=16$, the budget for total incident penalty width is $J$ per site. The unprotected spin carries no penalty. The independent $X,Y,Z$ attempt rates are each one. Here $\beta=1/(k_{\rm B}T)$. One clock unit does not specify a duration in seconds.

| Device and readout in the cooling paper | Spins | Largest interaction | Bell overlap at time 40 | Time to 90% overlap |
| --- | ---: | ---: | ---: | ---: |
| Unprotected | 1 | None | 0.25000 | 0.072 |
| Exchange singlet | 4 | Two spins | 0.36110 | 2.99 |
| Two Pauli checks | 4 | Four spins | 0.94006 | 68.79 |
| Three Pauli checks | 4 | Four spins | 0.99258 | 575.92 |
| Four faces | 4 | Three spins | 0.99259 | 575.61 |
| Planar example | 8 | Four spins | 0.91426 | 47.15 |
| Cubic example | 16 | Eight spins | 0.85203 | 26.96 |

The four-face design trades one fewer spin in each interaction against an extra term relative to the three-check design. Their 90% times are close. If $J/h_{\rm P}=1$ GHz, the ideal four-face 90% point at time 40 requires $\beta J \simeq 11.9982$, or about 4 mK. The table uses $\beta J=16$, or about 3 mK at the same energy scale. This uses the [NIST frequency-to-temperature relation](https://physics.nist.gov/cgi-bin/cuu/Value?hzk=). It omits parasitic couplings, refrigeration, synthesis of three-body interactions and errors during control. The study does not establish a crossover against an actively corrected device. [Cooling paper](paper/cooling.pdf) · [Exact results](runs/exact.json) · [Budget and physical sources](SOURCES.md)

## Provenance and replication

The arguments, code and exposition were developed with AI assistance. Separate model contexts read bounded proof questions and challenged assumptions. Their results informed the corrections above. No external human referee or experimental laboratory has verified the work. Priority has not been established. The [source audit](SOURCES.md) identifies the papers and versions used.

The [formal files](formal/README.md) verify selected steps. A review found that an earlier replay driver could accept a stale result if a process succeeded without writing a file. Each replay now starts from an empty output directory and requires fresh results on recomputation. The [failure test](tests/replay_guard.py) injects a successful process with no output and several other failures. The [replay](runs/replay.json) compares the archived numerical outputs on one machine. The separate [standard-library calculation](tests/verify.py) uses a different representation from the dense quantum generator. The [figure tests](runs/demo.json) exercise the actual script and simulated controls. The vector output was inspected separately. A complete browser layout test was unavailable. PDF checks include independent builds from extracted source archives and a [render audit](runs/pdf-audit.json).

A useful independent challenge would give a specific theorem and equation, identify a failed hypothesis or supply a finite counterexample with the Hamiltonian, jump operators, reference state and readout. A slow classical observable or a single failing logical choice cannot settle the unrestricted quantum question.
