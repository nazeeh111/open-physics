# What the Lean package proves

This is a local formalization of the spectral and comparison arguments. The outstanding estimates on the interacting Wilson measures are hypotheses. No declaration builds a four-dimensional quantum field theory.

## Replaying in an independent directory

Use the supplied source files, lakefile, toolchain and manifest in a directory containing no build products. With Git, elan and Python 3.11 or later installed, run from this directory.

~~~sh
lean --version
lake exe cache get
lake env python3 -IB verify.py > replay.json
~~~

The first two commands can download the Lean toolchain, repositories at the supplied pins and mathlib build products. A local installation with those exact dependencies can run just the last command. Leave the manifest in place. The record names all package revisions, source hashes, reported theorem dependencies and the result of a deliberate mutation. A different platform can change the toolchain description. Compare the mathematical inputs and the list of reports to [the replay evidence](../evidence/lean.json). The [run history](../REPLAY.md#check-the-lean-development) identifies which modules were checked together and which separately.

The checker runs Lean 4.19.0, checks the HEAD revision of every dependency against the supplied manifest, puts a fresh directory first in the import path, removes the project's regular build directory from that path and verifies each local module from source. It checks the requested reports against the set consisting of propext, Classical.choice and Quot.sound. It also changes the sign of the first raw coefficient in a temporary copy of the acceptance file, replays it and expects a type error in the proof of the stated equivalence. This tests one meaningful failure mode. It does not check the integrity of all existing dependency binaries or prove that each external mathematical hypothesis is true.

A lightweight diagnostic after dependency setup is available with the following command. The full verification above also checks the source list and negative control.

~~~sh
lake build OrderedAcceptance Pinning OneLevel Boxes Planes Crossed Records Exchange
~~~

## Independent targets

Start with [Acceptance.lean](Acceptance.lean). It specifies the matrix entries, the graph inverse and the right derivative directly. In particular, a gap means an interval of resolvent points of the generator. The inverse must be an everywhere-defined bounded linear map into its graph and be a two-sided inverse.

* **Challenge.resolvent_test** proves both directions, with a dense set, a complex Hilbert space, a self-adjoint strongly continuous contraction semigroup and its Hamiltonian. For the heat operators at times s and h the matrix test is equivalent to no spectrum in the open interval from zero to −log(r)/h. This equivalence supplies no dynamical bound.
* **Challenge.vacuum_and_mass** takes as additional data the sign, a normalized vector spanning the zero kernel, and a nonconstant heat orbit. It produces a positive finite first spectral point and controls the semigroup off the vacuum. That first spectral point need not be an eigenvalue.
* **Challenge.all_phases** uses continuous physical differences, full support, dense sets of complete probes and approximating scalar sequences with a common decay rate for their differences. The Hilbert space may vary with the phase. A zero weight for a singleton phase is allowed.
* **Challenge.from_experiments** starts instead with the projections and conditional correlation estimates of [the moving boundary argument](../paper/advance.tex). In particular the inputs do not include the decay bound on the differences used by all_phases. As in the paper, a sequence of estimates on a common mark is needed at every finite length. An input threshold 2c² < 1 gives the output multiplier c²/(1−c²). The approximation to physical readings, the moment shape, projection identities and local correlations are premises. The endpoint does not construct these experiments on an interacting family.

* **Challenge.growing_windows** in [WindowAcceptance](WindowAcceptance.lean) takes one finite sequence for each tolerance and two consecutive fixed second differences. The probe size, residual budget and length can all change. It propagates a violating ratio only through the available finite window. The conclusion needs the linear span of the tested words to be dense. Arbitrary complex linear combinations follow by the parallelogram identity and scaling. The finite criteria are hypotheses. No mass lower bound on the input Hamiltonian is used.

* **Challenge.ordered_strips** in [OrderedAcceptance](OrderedAcceptance.lean) starts with two orthogonal projections per matching layer. A budget covers the additive covariance errors. The selected steps of each time window may be nonconsecutive. The conclusion includes the raw matrix sign and the resolvent interval in each supported phase. The identification of the projections from conditional tables, their inequalities, and the cost and approximation hypotheses are inputs. The exact optimization over all rectangular arrays and the Gaussian construction are paper results.

* **Challenge.one_level** in [OneLevel](OneLevel.lean) starts with a rate on one family of reflected sequences. The next-level hypothesis pays a sum of coarse second differences whose available time intervals can be shorter, plus an error. The theorem propagates the rate to arbitrary refinements and passes matched readings to the phase average. The comparison and the first rate are hypotheses. The analytic and geometric estimates in [the refinement paper](../paper/lifts.tex) and [the word comparison](../paper/words.tex) have separate paper proofs.

The remaining challenge statements concern the comparison of projection errors, positive averages, the error charged to both thermal endpoints, and the finite two-score identity. Each theorem is also usable separately.

## Modules and their boundaries

| Source | Verified part | Still needed for the application |
|---|---|---|
| [Transfer](Transfer.lean) | Raw complex tests, bounded transfer spectrum, graph resolvent, nonnegativity, least spectral point, simple-vacuum conclusion | A physical representation and the dynamical test |
| [Ratios](Ratios.lean) | Growth of a violating moment ratio, propagation through a positive average | Actual shape and bounds of the readings |
| [Bridge](Bridge.lean) | Log convexity of physical differences, stability from two approximate differences, extension to complex matrices | A matched dense set and the common approximation |
| [Advance](Advance.lean) | Conditional variance calculation, finite rows of Hilbert projections, passage to vanishing defects and raw sign, scalar information recurrence | Local regression and transfer from the specified Wilson experiments |
| [Prediction](Prediction.lean) | Finite-table relative entropy, translation of the two predictors and contraction of Hellinger distance on marginalization | Conditional predictions, analytic derivative comparison and spatial symmetry |
| [Variance](Variance.lean) | Hilbert projection inequality, leakage charge and scalar rare-event bounds | The Wilson law, the covering and the estimates on the projections |
| [Thermal](Thermal.lean) | Finite nonnegative array bound for every transition, with both endpoints | Infinite trace estimates, the fourth return and continuum identification |
| [Score](Score.lean) | Two different differentiated intervals in a finite real spectral basis | Positive Poisson comparisons, continuity in length, tail and limiting estimates |
| [Count](Count.lean) | Positive quadratic forms of real feature kernels and relative truncation for first omitted index at least 6x | Gauge projection, many links, their conditional channel and the sharper constant 2e in the paper |
| [Wall](Wall.lean) | Finite matching and trace inequalities and a maximum principle | The optimization over coupled paths, compression error and enlargement of tori |
| [Filter](Filter.lean) | Detection and removal of upward transitions among a specified set of low levels | Uniform thermal tail outside the set, limiting roots, Lorentz covariance |
| [Sectors](Sectors.lean) | Scalar crossing alternative, sign covariance, positivity at all Fourier corners and cancellation outside an exceptional set | Four-dimensional geometry, cohomology, twisted comparisons and positive-spectrum estimates on patches |
| [Band](Band.lean) | Relative block estimate, Casimir moment remainder, lower bound on shared-edge motion, sharp incidence inequalities and the doublet constants | Gauge representations, the change of basis, infinite volume, perturbation theory and physical units are treated in the paper |
| [Window](Window.lean) | Squared weights for both signs of thermal energy differences, finite log convexity, one-sided boundary losses, growing probes and control of first differences | Conditional experiments, Wilson measure and the finite budgets |
| [WindowAcceptance](WindowAcceptance.lean) | First differences tend to zero under a positive average, passage from a spanning set to matrix positivity and resolvents | Matched fields and the hypotheses of Windows |
| [Angle](Angle.lean) | Two projections of one increment, sharp squared error inequality, prediction defect | Conditional expectation and bounds from the measure |
| [Layers](Layers.lean) | Propagation through matching layers with a sum of squared budgets | Identification of the layers with direct sums of martingale increments, uniform bounds on the coefficients |
| [OrderedAcceptance](OrderedAcceptance.lean) | Iteration over selected time steps, passage from their cost to the matrix test and the resolvent | Conditional estimates on the trajectory, reflection cuts and dense matching |
| [Repair](Repair.lean) | Local finite Gibbs trial, a single event cost, propagation with a fourth-degree bound on volume | Energy comparison and volume estimates on Wilson coordinates |
| [Pinning](Pinning.lean) | Cancellation of weighted volume, iteration with arbitrary barriers, exchange of two samples and two-cell reweighting | The analytic, geometric and path estimates of the [observation paper](../paper/pinning.tex), passage to continuous priors |
| [Refinement](Refinement.lean) | Second differences at longer steps, intervening ratios, summable comparison and induction from one resolution | Reflection positivity, local bounds on the terms and the first rate |
| [OneLevel](OneLevel.lean) | Matched second differences give the raw matrix and interval of resolvent points in all supported phases | Joint matching of a dense set of words in a physical construction |
| [Boxes](Boxes.lean) | Polynomial invariance of distant pairings and the exact minimum of the three-average test under its normal equation | Conditional resampling law, operator estimates for the stress observable and physical charges |
| [Planes](Planes.lean) | Cancellation under finite permutations, expansion over face subsets and the weight of a complete plane | Lattice geometry, transfer operator, Gibbs states and the conditional continuum comparison |
| [Crossed](Crossed.lean) | Two centered squares with four explicit cutoff errors, signed cubic minors, angular algebra, two rays and a finite sign threshold | Uniform local gauge construction, probabilistic error bounds, spherical averages, large-distance estimate and integer solves |
| [Records](Records.lean) | Finite rearrangement and squared singular values, moment interpolation, finite trace budget, covariance errors and detection given a spectral expansion and frame pairings | Kernel comparison, eigenmatrix construction, actual Wilson simulations, rank estimate and phase matching |
| [Exchange](Exchange.lean) | Minimum error count on a given circuit, common mass of two finite measures, affinity bound, single-edge commutator | Geometry, Wilson probability estimates, analytic propagation, sign rounding and the small odd weight |
| [Acceptance](Acceptance.lean) | Explicit endpoint statements in the preceding list | A solution of the remaining research problems |

The graph representation avoids assuming a bounded Hamiltonian or discreteness of the physical spectrum. In the finite thermal modules the eigenbasis is an input. The two uses of spectral data should be kept distinct. The [source audit](../sources/README.md) concerns other projects and their toolchains. No upstream module is imported into this Lean package.
