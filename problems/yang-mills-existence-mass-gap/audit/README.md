# Verification and scope

**The full problem is open.** A theorem in a specified model, a conditional implication and a numerical pilot are recorded separately. None of these checks is an award, human peer review or an arXiv submission.

## Checked inventory

The snapshot includes 245 standalone AMS articles, 4497 rendered pages, 716 finite control programs, and 2093 local axiom reports across 214 Lean files. The eight earlier articles and historical experimental data retain their original scope.

The [publication record](publication.md) identifies the 18 final editions, the reviewed sources and the unchanged proof text. The [closing assessment](paused.md) states what is still missing.

## What to replay

1. Use the [release inventory](release.json) and run `python3 verify.py` from the repository root. This verifies SHA-256 digests, checks each listed AMS archive against its working source, scans local Lean declarations and reruns the top-level Python controls independently, in isolated Python processes. The tests include exact rational and finite enumerations, negative controls, and floating-point comparisons. Their logs identify individual counts. They are checks on a proof, and some test only special cases or algebraic normalizations.
2. The [paper builder](../paper/build.py) compiles each AMS source in an empty directory from the archive, without shell escape. Use `python3 verify.py --inventory-only --papers` to check the sources with a local TeX installation. With the release TeX Live 2026 environment, use `--match` to compare regenerated PDFs byte for byte. Page review used rendered pages, including revised pages. Diagnostics for unresolved references, overfull or underfull boxes, missing characters and package warnings are fatal. The original eight non-AMS articles are preserved with their historical verification scope.
3. For the [local Lean project](../lean/README.md) first obtain Lean 4.19.0 and the pinned dependencies and cache indicated there. Run `python3 verify.py --inventory-only --lean` from here to build in a fresh directory. This check rejects modified tracked dependency sources, a wrong dependency revision, diagnostics, missing or duplicate axiom reports and extra axioms. The verification is for the local modules. The [assessment audit](sources.md) describes the separate upstream build records and the limits of our own source check.
4. See the [earlier project record](../earlier-investigation.md) for the preexisting C++ experiments, numerical settings and archived data. No new proof uses a fitted exponential from these runs. The current release does not claim a fresh replay of every historical simulation.

5. Run `python3 -B -I -S moments/test_moments.py -v` to exercise the [separate finite scalar moment package](../moments/README.md). Its eleven tests are separate from the top-level control count.

## Checks by independent agents

The [review folder](reviews/) contains technical returns from separate Codex agents, including objections to intermediate versions, corrected bounds, adversarial tests and in many cases standalone code. Paths beginning with `work/` and snapshot identifiers in these records describe the review workspace. The stable artifacts are the final [papers](../research-index.md), the checks in the repository root and the [Lean sources](../lean/). Earlier snapshot hashes can intentionally differ from the final manuscript after corrections. Review notes are preserved as evidence of what was checked, including any narrower scope or open item. They should be read alongside the final statements.

* The [slab review](reviews/dilation-slab-return.md) and [charge review](reviews/dilation-charge-return.md) test the complex continuation and the common polynomial domain. The [band review](reviews/dilation-band-return.md) caught a missing power of the energy cutoff in the norm iteration. The corrected constant is $\max(e^{-1},e^{-2})$. The [short-interval and mixed-field review](reviews/dilation-short-return.md) covers the strengthening and a sign correction in the improvement trace.
* The [radial](reviews/ir2-radial-return.md), [tensor](reviews/ir2-tensor-return.md), [full argument](reviews/ir2-full-return.md), [first derivative](reviews/ir2-derivative-return.md) and [boundary](reviews/ir2-edge-return.md) checks distinguish the hypothesis on the stress from a conclusion about the entire massless subspace. The exact finite tests exercise the Lorentz action, contractions, mixed terms, interval iteration and asymptotic coefficients.
* The [improved charge](reviews/improved-charge-return.md), [Euclidean transfer](reviews/improved-euclidean-return.md), [transverse comparison](reviews/transverse-weight-return.md), [flatness iteration](reviews/sharp-boundary-law-return.md) and [filter removal](reviews/sharp-boundary-limits-return.md) reviews distinguish fixed-order estimates from the remaining interval question. The [quadratic transfer](reviews/casimir-transfer-return.md) and [Maxwell example](reviews/casimir-charge-return.md) test the separate algebraic result.
* The [quotient spectrum](reviews/quotient-spectra-return.md) and [decoding](reviews/quotient-slope-return.md) reviews check sector multiplicities, transfer and the scope of the weak-coupling slopes.
* The [local comparison](reviews/uvlocal-return.md) and [propagation](reviews/uvpropagate-return.md) reviews check the transition from fixed shapes to a power separation. The [source audit](uv-log-check.md) spells out the required finite-cutoff estimates and why the signed residual is needed.
* The [Wilson source](reviews/wall-pin-return.md) and [rate](reviews/wall-rate-return.md) reviews test uniformity through coordinate ties, phase selection, prediction norms and a conditional variance bound. The [charge](reviews/charge-analytic-return.md) and [grid](reviews/charge-grid-return.md) reviews check the independent three-time test.
* The [plaquette comparison](reviews/plane-covers-return.md), [forest geometry](reviews/forest-link-return.md) and [forest spectrum](reviews/forest-spin-return.md) reviews test actual Wilson estimates and their distinction from comparison models.

* For the [rotation argument](reviews/rotation-recheck-return.md) the Euclidean order and boost sign were checked together after revision. The [cell geometry](reviews/cell-lattice-return.md), [averaging](reviews/cell-average-return.md), [limits](reviews/cell-limit-return.md) and [pressure](reviews/cell-pressure-return.md) reports cover the sixteen-insertion test.
* The [curl charge](reviews/curl-charge-return.md), [local detection](reviews/curl-local-return.md), [spectral calculation](reviews/curl-spectral-return.md), [combined argument](reviews/curl-combined-return.md) and [sharper estimate](reviews/curl-sharpened-return.md) treat the passage from the entire vacuum complement to a two-point lower bound. The field and rotation hypotheses remain explicit in Section 2.
* The [reflection calculation](reviews/tilt-reflection-return.md), [entropy gain](reviews/tilt-gain-return.md), [column approximation](reviews/tilt-column-return.md), [phase comparison](reviews/tilt-continuity-return.md) and [direct contraction](reviews/tilt-direct-return.md) test the spatial reflection proof. It uses the exponential of a sum when matching to the vacuum family. The product identity is used on the thermal space where the separated lifts commute.
* The [array](reviews/nuclear-array-return.md), [singular values](reviews/nuclear-finite-return.md) and [graph limit](reviews/nuclear-graph-return.md) checks cover the nuclearity comparison. The [Fourier](reviews/mag-fourier-return.md), [gluing](reviews/mag-glue-return.md) and [splitting](reviews/mag-split-return.md) reports address the finite-flux classification.

See the [contribution records](credits.md) for the allocation of work and review. The [research index](../research-index.md) distinguishes theorems within comparison models, sufficient conditions and consequences of estimates on a Wilson trajectory.

The remaining obstruction has physical units. One needs a strictly positive gap on the selected limiting vacuum complement for every group, including the exclusion of arbitrarily small positive timelike masses. See the [exact tests](../README.md).

## Pressure bound at low temperature

* The [band transfer](reviews/diagonal-transfer-return.md), [upper](reviews/diagonal-upper-return.md), [pressure](reviews/diagonal-final-return.md) and [lower](reviews/diagonal-lower-return.md) checks cover the diagonal calculation and its corrected information identities. The [spatial filter](reviews/crossing-filter-return.md), [two boundaries](reviews/crossing-wall-return.md), [smaller square](reviews/crossing-square-return.md) and [aggregate](reviews/crossing-aggregate-return.md) concern additional hypotheses in the earlier comparison of two residual limits.
* The [slit](reviews/cusp-analytic-return.md), [transfer](reviews/cusp-transfer-return.md) and [limit](reviews/cusp-limits-return.md) reports concern the sharp analytic obstruction. The [operator](reviews/staggered-operator-return.md), [lattice](reviews/staggered-geometry-return.md), [spectral limit](reviews/staggered-limits-return.md) and [combined](reviews/staggered-lead-return.md) reports treat the sixth spectral moment, use of both orientations and extraction over cover degrees.
* For [the angular proof](../paper/angular-pressure.pdf), compare the [frame](reviews/barrier-frame-return.md), [contact](reviews/barrier-contact-return.md) and [polynomial](reviews/barrier-angular-return.md) reviews with the [final argument](reviews/angular-pressure-contact-return.md) and [limits](reviews/angular-pressure-limits-return.md). The plus sign in equation (5.5) corrects the earlier draft. The final discussion of Theorem 4.2 of the cover paper now states explicitly where the Haar pressure bound is used.

The finite inequality for $J$ in Lemma 6.1 was checked using two exact rational calculations. Run both in the repository root with Python 3.10 or later.

~~~sh
python3 -I -B -S angular_barrier_check.py
python3 -I -B -S barrier_j_audit.py
~~~

The first uses degree 50 Bernstein coefficients on dyadic intervals and positive lower estimates for the inverse hyperbolic tangent. It also checks the second polynomial in the proof. The second uses Chebyshev principal values, a separate series bound, and centered Taylor coefficients. Both cover the first sector with 4 intervals of greatest depth 10 and the second with 330 intervals of greatest depth 17. These calculations certify the stated scalar inequalities. They do not check the gauge-field realization, holomorphic comparison or a physical spectral gap.

## Spatial gradients and Gaussian observations

The [Gaussian comparison](../paper/paired-walls.pdf) was checked separately for [martingale squares](reviews/paired-martingale-return.md), [the nonstationary chain](reviews/paired-chain-return.md) and [the sharpness examples](reviews/paired-cost-return.md). The exact and numerical programs distinguish the matrix optimization from the homogeneous limiting coefficient.

For the [spatial gradient theorem](../paper/spatial-dirichlet.pdf), see the [bridge calculation](reviews/horizon-bridge-return.md), [physical matching](reviews/horizon-matching-return.md) and [conditional coupling](reviews/horizon-coupling-return.md). The controls include distinct tilted and unweighted cases, the two temporal interfaces and conditional residual terms. The proof and the code do not establish the strict inequality in physical units.

The two independent winding programs have distinct release names. The pressure specialist's original is [bianchi_winding_check.py](../bianchi_winding_check.py). The separate momentum check appears as [bianchi_winding_audit.py](../bianchi_winding_audit.py). References in the reports retain the original working names. In the terminal variance examples the arbitrary binary prior is a mathematical control, separate from the Wilson law.

~~~sh
python3 -I -B paired_wall_check.py
python3 -I -B paired_chain_audit.py
python3 -I -B horizon_coupling_check.py
python3 -I -B horizon_bridge_check.py
python3 -I -B horizon_matching_audit.py
python3 -I -B compressed_path_check.py
~~~

## Gauge estimates and nonzero momentum

For the [lattice gauges](../paper/gaussian-frames.pdf) see the independent checks on [the frame law](reviews/frames-final-orbit-return.md), [energy covers and lifting](reviews/frames-final-hodge-return.md), [projected singular sets](reviews/frames-final-pressure-return.md) and [sharpness](reviews/frames-final-spatial-return.md). The final statement selects one connected component of the total space throughout. Concatenating independent copies of an input Gaussian field allows any prescribed finite set of exponents in the three-dimensional comparison.

The [continuum argument](../paper/global-gauges.pdf) has separate reviews for [homogeneous lifting](reviews/global-final-pressure-return.md), [compressed frames](reviews/global-final-orbit-return.md), [small energy](reviews/small-frame-return.md) and [lower bounds](reviews/global-final-spatial-return.md). The deterministic choice of geometric centers is restricted to the critical domain dimension with matching exponent. The stronger lower estimate in the final text uses the lower limit of the high thresholds as well as the upper limit. The two source tests originally called lift_general_check.py are included as [the frame tests](../lift_general_check.py) and [the projection tests](../lift_general_profile_check.py).

The [time-bond proof](../paper/temporal-gradients.pdf) received separate [angular](reviews/temporal-horizontal-return.md) and [contraction](reviews/bond-contraction-return.md) checks. The [momentum calculation](../paper/transverse-edge.pdf) uses the [mixed Fourier comparison](reviews/velocity-orbit-return.md), with additional [fast-variable](reviews/transverse-fast-return.md) and [shell](reviews/transverse-shells-return.md) reviews. The [replica argument](reviews/replica-causal-lead-return.md) checks a comparison at finite regulators. The [independent control of the Lean log parser](test_lean_log.py) covers both standard-dependency and zero-dependency messages and deliberate invalid reports.

## Short-circle pressures and splittings

The [first estimates](../paper/wilson-circles.pdf) have separate [pressure](reviews/wilson-final-pressure-return.md), [transfer](reviews/wilson-final-orbit-return.md), [spectral](reviews/wilson-final-hodge-return.md) and [lattice](reviews/wilson-final-spatial-return.md) checks. The [improved coefficient](../paper/holonomy-pressure.pdf) has [orbit integral](reviews/four-fp-return.md) and [tilted determinant](reviews/four-tilt-lead-return.md) reviews. The [background construction](../paper/cold-bridges.pdf) includes the refinements checked in the [pressure](reviews/coldplus-pressure-return.md) and [bridge](reviews/coldplus-hodge-return.md) reports.

The [action and crossing bounds](../paper/sharp-interface.pdf) received [root path](reviews/interface-final-orbit-return.md), [pressure](reviews/interface-final-pressure-return.md) and [geometric](reviews/interface-final-spatial-return.md) checks. Their one-sided range is essential to the [cyclic argument](../paper/cyclic-interface.pdf). See reviews of the [source](reviews/cyclic-final-source-return.md), [cover](reviews/cyclic-final-cover-return.md), [entropy](reviews/cyclic-final-entropy-return.md) and [general-group hypotheses](reviews/cyclic-final-general-return.md). The restriction to center-invariant vectors in one estimate may only be removed with the corresponding local hypothesis. For the splitting ratios see the checks on [the cylinder](reviews/cycle-final-lead-return.md) and [spectral conversion](reviews/cycle-final-spectrum-return.md). The comparisons with [neutral filters](reviews/pairing-final-neutral-return.md) and the [Hamiltonian calculation](reviews/neutral-final-kinetic-return.md) use their own operators.

Separate checks assess the [fourth-dimensional gauge comparison](reviews/harmonic-final-frame-return.md), [cubic removal](reviews/harmonic-final-normal-return.md), [length cap](reviews/long-wide-frame-return.md), and the [geometric](reviews/score-final-geometry-return.md), [dimensional](reviews/score-final-scales-return.md) and [volume factors](reviews/score-final-volume-return.md) for the local test. A local estimate on smooth probes does not imply uniform coercivity over a momentum band.

## Local measurements and transfer levels

* See the [translation review](reviews/compression-translation-return.md) and [relative entropy and moment review](reviews/full-compression-lead-return.md) for the hypotheses and proof of the [nested projection estimates](../paper/nested-effects.pdf). These require common local fields in one representation. The [finite](reviews/finite-jets-return.md) and [all-order](reviews/joint-jets-return.md) reviews of the [short-distance comparison](../paper/stress-jets.pdf) distinguish charge-carrying examples, mixtures and individual spectral measures.
* The [thermal integral](../paper/thermal-tuning.pdf) has an independent [transform and pressure check](reviews/thermal-final-roots-return.md) and a [check on the one-period test and oscillator obstruction](reviews/thermal-single-lead-return.md). For the [fermionic comparison](../paper/thermal-rectangles.pdf) see the [uniform pressure](reviews/rectangles-pressure-return.md) and [transfer](reviews/rectangles-transfer-return.md) checks.
* The [center extension](../paper/center-root.pdf) received reviews of the [root calculation](reviews/root-final-thermal-return.md), [matching with the cyclic comparison](reviews/root-final-cyclic-return.md) and [separation within a character](reviews/root-final-lead-return.md). The separation example has a sharp inverse squared logarithmic loss.
* The [graph Hamiltonian](../paper/charged-stars.pdf) admits a direct argument using vertical motions at a vertex. See the [quadratic form](reviews/vertical-form-return.md), [control and Casimir identity](reviews/vertical-roots-return.md) and [exceptional loops](reviews/vertical-loop-return.md). Earlier reports on heat kernels and thinning refer to a different argument with stronger restrictions.
* The [short-support bound](../paper/local-compression.pdf) uses a [conditional Gaussian comparison](reviews/micro-gaussian-return.md), [transfer and tails](reviews/micro-transfer-return.md) and a two-scale refinement. See the checks of [geometry](reviews/micro-sharp-geometry-return.md), [repeated comparisons](reviews/micro-sharp-transfer-return.md) and [the lower test](reviews/micro-sharp-packet-return.md). The relevant upper cutoff is in lattice energy units.

The [reviewed Ward citation](../ward-gap-review.md#cite) identifies the historical version. The current article carries the later [abstract correction](https://github.com/nazeeh111/open-physics/commit/bc8674e06329415e7b04e124ef47a57aa0d20e52). Its source and archive agree byte for byte with the correction. Its PDF was regenerated using the common TeX Live 2026 build and all seventeen pages checked.

## Momentum and transition checks

* The [interval comparison](reviews/periodic-rank-thermal-return.md), [rank test](reviews/periodic-rank-root-return.md), [nested grids](reviews/dense-phase-return.md) and [spatial estimates](reviews/periodic-main-root-return.md) concern the change of thermal boundary conditions. The [compact model](reviews/compact-transfer-physical-return.md) tests what can fail in that step.
* The [spatial diameter estimate](reviews/raw-diameter-return.md), [population bound](reviews/calibrated-phase-return.md), [positive transition comparison](reviews/twins-volume-return.md), [rotation argument](reviews/twins-rotation-return.md), [extraction](reviews/twins-extraction-return.md), [trace comparison](reviews/periodic-trim-return.md) and [selection](reviews/periodic-selector-return.md) check distinct stages of the argument. The preliminary comparisons and the final separated-word theorem use different hypotheses. The [boost](reviews/local-fiber-boost-return.md) and [local test](reviews/local-fiber-periodic-return.md) reports concern detection at a prescribed momentum.
* For the count of absolute energies see the [crossing estimate](reviews/momentum-spatial-return.md), [finite symmetry sectors](reviews/momentum-symmetry-return.md), [periodic moments](reviews/fluctuation-nested-return.md), [opposite modes](reviews/paired-reflection-return.md), [growing matrix size](reviews/volume-positive-return.md), [initial state](reviews/frame-halves-return.md), [multiplicities](reviews/frame-volume-return.md) and [stationary comparison](reviews/stationary-release-return.md). The [reflection argument](reviews/layers-form-return.md) and [lower count](reviews/layers-rank-return.md) apply to a separate graph model with additional loops.
* Other checks cover [scalar pairs](reviews/scalar-pair-return.md), [spectral growth](reviews/growth-boost-return.md), [diagonal response](reviews/diagonal-response-physical-return.md), [pressure coefficients](reviews/pressure-curl-return.md), [near-cone levels](reviews/windows-density-return.md), [gauge orbit averages](reviews/gauge-response-roots-return.md) and [conditional curvature](reviews/plaquette-quarter-physical-return.md).

The response controls at short distances and the conditional comparisons of vacuum spectra do not prove the required strict inequality in a physical momentum band. A rank refers to an indicated operator or Gram matrix in its own Hilbert space. Counting a transition and counting an absolute transfer level are distinct operations.

## Observations on several scales

* Compare the [posterior estimate](reviews/history-cubes-posterior-return.md), [rank argument](reviews/history-gaussian-rank-return.md), [selection](reviews/history-selection-tv-return.md), [Gaussian calculation](reviews/ball-assembled-gaussian-return.md) and [spectral check](reviews/ball-spectrum-phase-return.md) against [the ball paper](../paper/ball-information.tex). The [second calculation](../ball_cross_independent.py) tests finite covariance formulas. The theorem on finer histories assumes comparison estimates and phase data. No passage from small variation to small entropy without tail control is used.
* For the quantum observations, see the [extension check](reviews/quantum-cubes-root-return.md), [sharpness check](reviews/quantum-cubes-physical-return.md), [positive order](reviews/electric-lead-return.md), and [cutoff estimate](reviews/cutoff-chamber-return.md). Bounds for a fixed patch, a growing union of cubes, and link-space truncation answer different questions.
* The [one-grid test](reviews/one-grid-exact-return.md), [five-frequency test](reviews/column-five-return.md), [column count](reviews/columns-calibrated-lead-return.md), [plaquette variation](reviews/fourth-variation-roots-return.md) and [heat products](reviews/heat-products-physical-return.md) each have separate hypotheses. The last three comparisons involve several limit orders. A periodic signal measures differences and may have support from more than one initial state.

The review files are internal checks of specified steps and include objections to earlier versions. They do not certify every line of the assembled articles. The archive, finite controls and formal steps can be replayed separately. Read the [source comparison](group-recheck.md) before using an external construction. No manuscript here is evidence that the open infrared estimate follows from local convergence.

## Checks on the longer iteration

* The [change of variables and recurrence control](../conditional_flux_check.py) computes the curl on all 7,776 oriented positive faces of a small four-dimensional grid, checks an adjoint identity on two-forms, inverts noncommuting tree shifts and tests an exact recursion with off-diagonal feedback. The [angular and moment control](../conditional_flux_angular.py) uses rational matrices and an independent finite color rotation calculation. It tests the coefficient 21/2, the Schur residual and the positivity of the first nine moment matrices by their pivots. These are checks of particular identities and examples.
* [ConditionalFlux.lean](../lean/ConditionalFlux.lean) proves both iterations from scalar inequalities. In particular the faster estimate assumes the last coefficient vanishes. It does not establish the analytic estimates giving those recurrences.
* The [article](../paper/conditional-flux.tex) uses the same input action, observation and selection estimates as the [ball calculation](../paper/ball-information.tex). The proof retains actual history marginals when reducing a pair of observations. The variation estimate alone would not justify the entropy asymptotic. Section 10 separately controls a density and the cost of the discarded mass. The result is conditional on the stated hierarchy and has no fixed positive physical separation in its final asymptotics.

## Physical degree four

The [physical multiplet paper](../paper/physical-axes.tex) takes fixed registration, then finer cutoff removal and the volume limit for each fixed finite list, before taking the growing registration limit. Its passage to a supported phase of zero weight uses all fixed even arities before the positive tilt is removed. The hypotheses include localization and product comparison at positive separation with spatial coordinate ties. The [group statement review](group-recheck.md) is separate. These input estimates and their specialization to an externally constructed theory have not all been formally verified here.

The [rational polynomial check](../physical_axes_check.py) differentiates the fourth power of the Minkowski quadratic before imposing any special kinematics. It checks all 441 entries against the rest formula and the exact energy marginal. It tests sample ranks, the one-sided boundary value and the strip coefficient by a separate radial integration. The [Lean module](../lean/PhysicalAxes.lean) includes the tilt limit, the rest kernel characterization and the Chebyshev coefficient bound. The two spectral measures in Section 10 of the article are examples at the level of translations. They do not realize the asserted gauge dynamics.

## Translation ranks

In [the translation-rank paper](../paper/boundary-ranks.tex), Theorem 1.1 uses Lorentz covariance in a given positive-energy representation. The boundary matching in Theorem 4.1 requires the history, reflection and mark inputs of Section 3. Theorem 6.2 uses physical projection in positive-semidefinite order before testing a small eigenvalue. A norm approximation with an unquantified error would fail as an additive comparison on that eigenvalue. The binary experiment records both sampled indices. The theorem gives a necessary lower bound on the error, with no matching upper bound for the Wilson law.

The [finite control](../boundary_ranks_check.py) compares Fourier determinants with triangular products, reconstructs a two-mark boundary prediction and computes a separate family of signed binary laws by direct summation. The [Lean module](../lean/BoundaryRanks.lean) verifies the finite complex rank obstruction and its inheritance under a positive additional quadratic form, as well as counting, threshold and observation identities. It does not formalize the spectral asymptotics or the history.

## Thermal transitions and Fourier phases

In [the transition-rank paper](../paper/transition-ranks.tex) the fixed budget applies to combined column norms before the growing delay. Changes precede the independent random Fourier phases. The rank approximation may depend on the phases. The cap concerns momentum weights, with no bound on the number of energy transitions per mode. The signed differences in the periodic trace converge in law after fixed positive heat padding. The proof never interchanges fixed-delay convergence with an exponentially growing multiplier. Phase preparation is held fixed through the regulator limits.

The [exact finite checks](../transition_ranks_check.py) compare exterior-volume sums with direct enumeration over 256 sign assignments, calculate rational projections onto graph complements and check the two-sided thermal trace, interpolation matrices and dimension counts. Signs suffice for the quadratic mean calculation. The logarithmic estimate uses continuous circle phases. The [Lean module](../lean/TransitionRanks.lean) proves finite inequalities including the passage from the one-step extension bound to the determinant estimate. The analytic and physical implications are separate.

## Perimeter coefficient and null generator

The [Wilson paper](../paper/perimeter-limit.tex) uses the [joint strip bound](../paper/gaussian-strips.tex) at a fixed face location across distinct slices and the [short rectangle estimate](../paper/perimeter-tails.tex). No independence of slices or of adjacent square boundaries is assumed. The area result is an upper bound on a limsup after taking a periodic volume limit. The static force is for external charges. None of these estimates supplies the strict spectral inequality in a reconstructed vacuum.

The [finite controls](../perimeter_limit_check.py) use rational Dirichlet and free graphs, with an additional floating-point check of the Fourier normalization. They verify 330 stopped paths in a finite Dirichlet example, signed currents under three translations, noncommuting bond derivatives, all 128 sign assignments for two adjacent squares, tensor Casimirs and 25 rational Fourier bounds for SU(2). The [Lean file](../lean/PerimeterLimit.lean) includes a scalar variance argument, the current identity, the quadratic comparison and the two successive secant bounds. It does not formalize integration on a Lie group, the conditional-law arguments or the asymptotics.

The [null translation paper](../paper/null-primitive.tex) gives a conditional implication for the selected phase. The general equivalence uses stress, energy-cut and local charge hypotheses. The absolute cost lower bound concerns the particular Maxwell trial and approximation criterion in Section 7. It is distinct from the lower bound on growth of the optimized Euclidean quotient. See the [finite checks](../null_primitive_check.py) and [Lean inequalities](../lean/NullPrimitive.lean).

## Counts in a fixed interval of total energy

The [energy window proof](../paper/sector-entropy.tex) fixes a physical density and an accuracy, then chooses a total energy width independent of spatial volume. The mesh is removed at each period before taking the spatial limit. The operation parameter varies in the same periodic system with the same bare coupling. The thermal matching hypotheses include a common sector decomposition by relative momentum, spatial lifts, derivative control and the selected local tests. The proof handles selection without dividing by a single-phase probability. The required low-density upper count remains unproved.

The [finite checks](../sector_entropy_check.py) test three noncommuting matrix columns with a two-cell entangled input, all 450 listed polynomial identities of the resolvent calculation, 2368 conditional type classes and two sector comparisons. They also include 25 floating-point midpoint quadratures. The [Lean statements](../lean/SectorEntropy.lean) include the scalar complex kernel identity and finite bounds on concentration, summation and measurement. They do not verify the analytic continuation, spectral extraction or Wilson matching assumptions.

## Finite circumference

The two 19 December additions use a common periodic Wilson measure for the lattice assertions. The planar sharpness example in the first paper has a different scope. The repetition argument in the second uses joint higher correlations and varying rectangles at fixed bare data. The estimate on a signed transition uses the positive weights of the two endpoints. Neither preprint proves a strict physical rate above the light cone.

The thermal-cone check compares a double Fourier integral with a residue calculation at 25 sampled frequencies, checks 2,592 continuation inequalities and tests a polynomial identity in rational arithmetic. The circumference check includes independent Fourier arguments in an alternating trace, 700 matrix comparisons, 1,004 irregular configurations, 490 folded momentum pairs, 2,307 finite common origins and 1,296 signed-energy events. The three-run test refutes a proposed uniform gain in one reflection iteration. These are finite controls. The local Lean files add 29 axiom reports. They include the deduction of a relative bound from uniform exponential control and the common-origin result for an arbitrary nonempty system of real intervals. The analytic trace estimate itself is on paper.

The corrected energy-density paper has a new bibliographic citation and regenerated source archive and PDF. Previous review links refer to their pinned versions. The proofs and physical assumptions of that paper are unchanged.

## Unrestricted mesh shifts and one exterior test

The arbitrary-shift inequality holds at the regulator. The passage to physical units uses short-period pressure bounds and keeps volume fixed through cutoff removal. Positive lower trace density at a fixed temperature is additional in the largest-atom theorem. Its Fourier conclusion only concerns vague limits. The slab paper needs a relative spectral estimate for arbitrary exterior contractions and, for the stronger rate, an additional radial pressure inequality. Neither argument gives a strict improvement in a positive physical momentum band.

The integer check multiplies mixed tensors for unequal index spaces in 12 cases, enumerates every link in two small periodic sign-group models, compares four covers after an axis exchange and verifies four strict pressure inequalities before taking logarithms. The latter tests have transverse periods of one mesh step. The 64 finite atom tests use a discrete product distribution. The slab check uses 1,024 exchange and 256 radial intervals, 16 noncommuting overlap examples and 48 finite spin systems. Together the Lean files add 33 axiom reports, including a finite Gram-matrix inequality on arbitrary finite sets. They do not formalize Wilson reconstruction or the analytic pressure argument.

## Spin-two and null tests, rare transitions and time averages

The spatial and null tests use local charges in a specified relativistic theory. Their comparison measures illustrate what the spectral assumptions alone can imply. The two preparation papers assume local operations and matching on the same periodic trajectory. The sharp matrix example for square roots uses just a time flow. It tests an operator inequality and does not realize the spatial hypotheses.

The controls include 1,050 timelike and 42 null projection tests, 4,997 scale comparisons, 768 rational cone and shell checks, 84 positive compact measure checks, 672 tilted moment ratios and seven finite-dimensional ground-state systems. They mix exact arithmetic with explicitly limited numerical tests. The four Lean files add 79 axiom reports. They cover finite steps in the proofs. Continuum identification, asymptotic estimates and the use of charge laws still require mathematical review.

The [independent preparation reading](reviews/rare-cells-return.md) records the draft hash and the sections covered. The [shifted trace review](reviews/shifted-comparison-return.md) and the additional program `shift_review_check.py` test the previous two papers. In particular the latter computes an example in which the real quadratic form at nonzero shift exceeds its zero-shift value away from the tuning temperature.

## Local factors and the improved heat-trace power

The new 1/24 upper power requires one pressure comparison at a shorter positive side. The time and momentum conclusions concern the original heat trace after choosing origins within central summands. Arbitrary absolute momentum labels are not bounded. The spectral-factor paper assumes local operations and estimates on the selected phase. It controls the preparation state after conditioning. Neither paper proves an exclusion of spectral accumulation at zero.

The local-factor control checks 216 noncommuting Laurent paths, 120 probability identities and 47 Hamming bounds exactly, with 12 additional numerical derivative comparisons. The axial control checks 69,192 pair spacings, 504 placements, Fourier cycles, the endpoint inequalities and joint slab contractions. The modules add 35 Lean reports. These cover finite steps, including factor order and the derivative of a right symbol. Spectral factorization, operator limits and the analytic continuation are on paper.

The revision to Section 5 of the [relative comparison](../paper/relative-thermal.pdf) uses heat times at least two in its chosen unit. The [earlier draft](https://github.com/nazeeh111/yang-mills-existence-mass-gap/blob/2349d668293a232c63da2eb60e19e466836fa0dc/paper/relative-thermal.tex) stated an extraction for all positive times at fixed volume. For a specified short length the onset in volume can depend on that length. The corrected argument bounds the needed tails using time one. Both arguments in the shifted profile are now explicitly on the mesh. The conclusions are unchanged.

## From fixed distances to a single annulus

The physical identification requires the same mixed pairs, reflection space and phase. Replacing the whole tested space by an auxiliary space with unobserved slow vectors could invalidate the gapped direction. The prediction test needs a uniform localization estimate across the retained levels. The heat-bath obstruction is for a finite marginal of the selected retained grid, with both exteriors integrated out. The proof uses the physical assumptions to infer low update frequencies in the gapless alternative.

The 51 Lean reports cover parts of the three proofs, including the comparison of two time delays, the treatment of positive weights and the cancellation in the resolvent estimate. Finite controls include 36,627 seam tests, 7,488 determinant increments, 256 critical observation masks, 480 mixed Haar terms and 192 resolvents. [Independent shell checks](reviews/physical-shells-return.md) and `shell_review_check.py` give a further polarization and subspace test. The critical example in the boundary paper is a separate model.

## A logarithmic derivative estimate for measured heat

[The finite-matrix theorem](../lean/MeasuredHeat.lean) proves the continuous-time inequality in [Conjecture 6.1](https://arxiv.org/pdf/1808.06717#page=21) at a positive measurement for a real symmetric substochastic matrix, nonnegative profiles of norm at most one and positive time. The file uses the exponential of a continuous linear map and ordinary derivatives. It has 38 printed axiom reports. The support test at zero, general semigroups, optimality, the second proof, cyclic conditioning and the return to the actual mesh are on paper. The logarithm is undefined for an identically zero measurement.

The independent control `measured_heat_check.py` uses rational Poisson and logarithm enclosures on 102 measurements with 12 additional disconnected cases. It verifies 96 exact moment identities and checks all 1,530 nonempty events in six cyclic laws numerically. The tilted Fourier quadrature is numerical evidence only. The concentration bound for a moving cut is uniform after normalization by a short heat trace. Mesh comparison errors are taken at fixed physical period.

## Three intervals at a fixed physical separation

[The three-slab paper](../paper/rotating-bridges.pdf) uses the average of a bounded conditional covariance excess in the unweighted periodic measure. The derivation retains the tangential twist on the diagonal torus. A wrong displacement of every translated input cancels the signal. Using only coordinate continuation can leave a variance of order the spatial volume after normalization. The independent script `no_rate_check.py` tests those issues, including 1,680 exact Fourier reproductions, 15,189 numerical estimates of the slit potential and 12 cyclic identities. The main control checks 2,304 conditional projection triples, 1,299 exact Gram entries, 111 exact filtered identities and 18 numerical antipodal estimates.

The [retained-record argument](../paper/retained-bridges.pdf) needs finite-period estimates through both sides of a separating region. The proof controls the errors from replacing predictions in the original, unweighted law. It applies the auxiliary score bounds after cutoff removal at each fixed period. Its controls include 32 information calculations, 49 finite subgroup orbit weights, 64 displacement identities, 600 projection updates and 200 Green function and spectral identities. The 43 new Lean reports for the pair of papers concern individual inequalities and identities. They do not formalize the conditional information hypotheses, Wilson interpolation, full reconstruction or strict infrared estimate.

## Local entropy, winding currents and shrinking observations

Three bounded reviews examined the [logarithmic estimate](reviews/logarithmic-effects-return.md), [prediction example](reviews/winding-predictions-return.md) and [comparison on the specified Wilson history](reviews/shrinking-probes-return.md). The [decisions and amendments](reviews/local-tests-disposition.md) identify the qualifications on the entropy theorem and on exact conditional averaging after smoothing. The reviews are independent agent checks with the stated source dependencies.

* The [entropy checks](../logarithmic_effects_check.py) test 144 logarithmic inequalities, 121 separated double commutators including overlap controls, 1,152 energy-interval cases and 72 tensor and band identities.
* The [prediction checks](../winding_predictions_check.py) include exact spin and conditional projection identities, three short periodic examples and a numerical comparison of the same current pairing by two methods on 256 states.
* The [probe checks](../shrinking_probes_check.py) include 469 moving-width cases, 16 interpolation examples and 65,536 states of a joint law. The disjoint prediction formula was exact. The overlap example gives a nonzero error.

The new PDFs were built from their standalone archives, compared byte for byte and checked on rendered pages. The two added Lean modules were built against the pinned project dependencies. The 17 new standard-axiom reports were checked together with the 1,942 earlier reports after checking that earlier sources were unchanged. These counts describe parts of the arguments, without certifying the full papers or the external construction.

## Binary measurements and physical energy

The [review decisions](reviews/binary-measurements-disposition.md) record six separate checks of the five papers. The [source audit](december-20.md) identifies the construction used. The local checks use examples or specific inequalities. They do not prove a Wilson infrared estimate.

* The [boundary calculations](../binary_windows_check.py) and [independent replay](../binary_windows_audit.py) test the finite inequalities and discretization.
* The [neighboring shifts](../adjacent_energy_check.py), [additional phase examples](../adjacent_energy_audit.py) and [angular trials](../angular_trials_audit.py) examine signed transitions, conditioning, graph tests and common trials.
* The [momentum-density controls](../binary_stress_check.py) and [independent controls](../binary_stress_audit.py) include comparisons with low-energy tails. The [clover calculations](../clover_section_check.py) and [second check](../clover_section_audit.py) address the local event, including its scale and geometry.
* The [spatial moments](../spatial_moments_check.py) and [independent replay](../spatial_moments_audit.py) check constants, derivative weights and the distinction between two powers.

All five standalone archives reproduced the PDFs byte for byte. Rendered pages were inspected. The five new Lean modules add 41 scheduled reports. The combined check uses the earlier build evidence for unchanged files and new builds with the same pinned dependencies. The reports cover the listed scalar, finite and limit arguments. They do not formalize the complete analytic or field-theoretic proofs.

## Fields and finite-period tests

Three new reviews address the [real-time fields](reviews/ordered-fields-return.md), [thermal exponent](reviews/thermal-edges-return.md) and [periodic comparisons](reviews/periodic-corrections-return.md). The [decisions](reviews/thermal-tests-disposition.md) include the exclusion of the stronger mesh estimate. Each check used a bounded packet and its stated dependencies.

* The [field checks](../ordered_fields_check.py) and [independent tests](../ordered_fields_audit.py) address noncommuting products, signs, the order of root and regulator limits, and zero-probability characters.
* The [thermal calculations](../thermal_edges_check.py) test the exact interpolation exponents, 30 rational transfer examples, 90 heat shifts and 147 boost calculations. The [independent tests](../thermal_edges_audit.py) check thermal signs, interior heat factors, a continuous-spectrum limit and the growth of alternating traces. The independent proof of the interpolation is in the review.
* The [periodic checks](../periodic_corrections_check.py) and [independent calculations](../periodic_corrections_audit.py) include 302 interpolation differences, 1,485 pairs of nodes for the sharper rate, two spin-chain tests and an obstruction to dropping uniform tail control.

The three new archives reproduced the PDFs byte for byte. The rendered pages and the pinned formal-source destinations were checked. Four local Lean modules were built against the pinned project, adding 31 scheduled reports. The combined check retains the earlier evidence for unchanged sources. The formal statements concern inequalities, limits and compactness under explicit assumptions. The analytical reconstruction, complex interpolation, charge proof, and missing Wilson rate are outside that coverage.

## Excited-state transfers and spacelike filters

The [review record](reviews/transfer-disposition.md) links the six internal reports. For [the fixed-patch theorem](../paper/null-pairs.pdf) review included the geometry of the endpoint displacement, tube domains, dependence of the edge-of-the-wedge neighborhood on the real coincidence balls, and propagation of the Chebyshev coefficient estimate through zero squared length. The conclusion is conditional on the local physical assumptions. No positive excess in the Wilson rate was verified.

The six local Lean modules include the identity theorem along the two parameter curves once a common analytic extension is given. They also cover the ellipse and orbit bounds, exponent inequalities, several sampling estimates and an exact minimization in the free example. They do not construct the extension or prove the operator, gauge field or regulator-limit arguments. Independent Python checks include exact rational and numerical tests. The [endpoint control](../clover_endpoint_audit.py) uses a deterministic periodic $SU(2)$ link field with all translated patches and its gauge transform. Its spatial average has no interpretation as an ensemble expectation.

All six new AMS articles were compiled from the archived sources, rebuilt to matching PDF bytes and checked page by page. In-text links to companion manuscripts published together refer to the versions in this [inventory](release.json). The upstream line references used in these six papers were checked against the October manifest and the compiled PDF destinations.

## Final three-point criterion

The [closing record](paused.md) describes the exact scope of the result. The [review decisions](reviews/one-triple-disposition.md) identify the corrected time ordering and two distinct mathematical reads. The accepted 21-page paper includes the two-variable continuation, both charge tests, phase average, signed inversion, diagonal formula, prescribed schedule and calibrated Wilson prescription. Its controls and the nine local Lean results address constituent steps. The strict rate and the interacting physical gap are unproved.
