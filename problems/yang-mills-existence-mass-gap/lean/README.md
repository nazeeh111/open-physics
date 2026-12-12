# Formal scope

## Ward comparison

The December 12 additions use the existing Lean 4.19.0 and mathlib v4.19.0 pin. For the [paper](../paper/ward-gap.pdf), run the following from this directory after obtaining the pinned dependencies.

```sh
lake build WardStrip WardSpectrum
lake env lean -DwarningAsError=true WardAcceptance.lean
```

* [WardStrip.estimate](WardStrip.lean) proves the analytic estimate of Lemma 2.1 for a complex function holomorphic on the union of the strip and the two half-planes, continuous on its closure and satisfying the stated decay there. This includes the annulus map, the two kinds of boundary and the maximum modulus argument.
* [WardSpectrum.full](WardSpectrum.lean) proves that the spectral integral estimates corresponding to (2.3) imply vanishing of the bounded projection on the full space. The hypothesis gives a finite measure for each word and identifies the projection norm squared with its measure on the open interval. The proof allows the constants and onset times to vary with the word and subthreshold rate. `witness` extracts a finite window of positive measure bounded away from zero from any positive-energy mass.
* [WardAcceptance](WardAcceptance.lean) imports and applies both at separately stated types. A Dirac measure at energy one satisfies the decay hypothesis with parameter two and gives nonzero mass to the interval with the right endpoint included. The upper endpoint must remain open.

All nine new proof declarations and three acceptance checks compiled. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. No admissions, custom axioms or native computation enter these proofs. The field construction, Ward identity, derivation of the analytic and spectral hypotheses, fixed-interval test, small-weight estimate and examples are outside these Lean declarations. In particular the positive Yang–Mills rate is still missing.

## Earlier verification

The project pins Lean 4.19.0 and mathlib v4.19.0. The December 3 clean build compiled all fifteen project modules from empty project outputs against the pinned dependency cache. It completed 2,208 jobs without warnings. All 56 audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

From this directory, run the build and print the declaration audits as needed.

```sh
lake exe cache get
lake build
lake env lean EventDistance.lean
lake env lean RectangularWeights.lean
lake env lean FisherBound.lean
lake env lean WallContraction.lean
```

On December 2, 2026, the two original modules compiled into a new empty output directory. An ordinary `lake build` also exited successfully in an isolated dependency tree with empty project outputs and a populated pinned mathlib cache (1,374 jobs accepted, no warnings). The published source modules match those build inputs. The direct invocations print the axiom audit. The four original declarations depend on `propext`, `Classical.choice` and `Quot.sound`.

* `RectangularWeights.complementary_product` proves the product of complementary tree-level inverse couplings equals the square of the common inverse coupling for four arbitrary positive lengths. `capped_pair` proves two bounded complementary weights bound the common inverse coupling. The inputs are real numbers.
* `EventDistance.tendsTo_one` treats functions assigning numbers in [0,1] to events. Under a fixed domination constant and concentration on events of arbitrarily small reference mass, the supremum of absolute probability differences tends to one. Taking all measurable events recovers the total variation convention in the note. This proves the last abstract implication in the bounded-coupling case. Its hypotheses about events are explicit inputs.
* `EventDistance.tendsTo_one_of_events` allows a different event at each cutoff. If its probabilities approach one and zero in the two families, event distance approaches one. This is the final implication used with growing mixed couplings. The proofs that the Wilson probabilities satisfy these limits are in the manuscript.

The Wilson action, compact Lie group orbit bounds, torus partition estimates, diverging-coupling extension, Hilbert-space reconstruction and Clay statement have no Lean proofs here. The upstream assessment was inspected at a pinned source revision. Its full proof stack was not rebuilt in this project.

The follow-up module `FisherBound` proves the quadratic-root estimate, a rational contraction deficit and a uniform strict contraction from the scalar Fisher–Casimir inequality. Its three declarations depend on the same three standard axioms. The three-target package passed an isolated ordinary build (1,422 jobs accepted). The analytic integration-by-parts inequality, group Fourier inversion, graph geometry, Wilson estimates, physical wall criterion and Gaussian calibration are mathematical proofs outside this Lean verification.

The `WallContraction` module proves mean preservation and the weighted L² contraction for arbitrary finite source and target probability spaces given the stated one-step minorization. This includes a minorization constant of one and zero-mass states. The stationary-kernel corollary iterates the norm bound to (1−c)ⁿ after n steps. These four additional declarations have only the same standard axioms. Its domain is a finite Markov kernel with real observables. Passing to continuous link variables and proving the Wilson minorization for their conditional kernel are analytic steps in the paper.

The final isolated build on December 2 started with empty project artifacts and a cached pinned dependency tree. Ordinary `lake build` rebuilt all four project libraries, exited successfully without warnings, and printed all eleven axiom audits. The four source files in that build were compared byte for byte with this release.

## Conditional update moments

`SweepMoment` proves conditional-product cancellation for finite fibers and the corresponding endomorphism polynomial identities, including telescoping one-update residuals. The physical spectral conversion, the link support bound, the SU(2) plaquette and slab estimates, and the SO(3) heat-kernel example use analytic proofs. The final five-target `lake build` rebuilt all five local modules against pinned dependencies and exited successfully without warnings (1,524 jobs). All fifteen audited declarations depend only on the three standard axioms above. To print the four additional audits, run `lake env lean SweepMoment.lean`.

## Layer bound

`LayerBound.symmetric_convex_bound` proves the finite-sequence implication behind the positive-time estimate. Its inputs are nonnegativity, a total sum bound, periodic reflection symmetry, the initial-step inequality and discrete convexity away from contact. The Wilson reflection-positivity proof that supplies those inputs is analytic. Run `lake env lean LayerBound.lean` to print all three module audits.

The clean six-module build passed without warnings on December 3 (1,526 jobs). All eighteen audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Action variance

`WardVariance` proves the variance identity for finite weighted observables and the half-coefficient near-equality argument. In particular, convergence of Var Y, Var J and Cov(Y,J) to d/2, 2d and d implies Var(Y−J/2) tends to zero. The Wilson integration by parts, local flat comparison and Gaussian field limit are analytic inputs outside Lean. All seven project modules passed a clean build with pinned dependencies. All 23 audited declarations use only the three standard axioms. Run `lake env lean WardVariance.lean` for this module's five audits.

## Continuum trace counting

`UVTail` proves the eventual positive-window mass and its relative limit for a locally finite Borel measure with the specified regularly varying cumulative law. Its three declarations are part of a successful eight-module clean build (1,629 jobs). All 26 audits depend only on the standard three axioms. The Tauberian deduction of the cumulative law, the stress tensor spectral representation and the infrared constraints are analytic. The upstream continuum construction uses a different pinned verification package. Run `lake env lean UVTail.lean` to inspect the three new audits.

## Cubic averaging and phase selection

`CubicDetection` verifies the vector-valued Vandermonde cancellation for distinct complex nodes. `PhaseSupport` proves that a continuous nonnegative function of a phase vanishes everywhere if it has zero expectation under a full-support probability measure. It also bounds the pointwise error in terms of a neighborhood mass and modulus of continuity. The clean ten-module build exited successfully (2,198 jobs) and all 31 declaration audits use only the three standard axioms. The relativistic representation, spectrum reduction, Wilson sweep and application to the upstream phase hierarchy remain analytic. Run `lake env lean CubicDetection.lean` and `lake env lean PhaseSupport.lean` for their audits.


## Time propagation in an ordered sweep

`TimeVariation` bounds the displacement of a finite path by its total height variation when each edge satisfies the time-versus-height inequality. Removing stages preserves this bound. Repeating a height adds zero variation. Each forward–reverse sequence of heights 0, ½, 1, 1, ½, 0 contributes two, giving a bound of 2n for a path in n sweeps and 2n+1 with a terminal neighbor one step away.

The Lean theorem takes lifted time coordinates, the edge inequality and the ordering of path heights as inputs. The [finite geometry checker](../sweep_test/propagation_check.py) tests Wilson co-plaquette adjacency and the fixed temporal-parity convention on periodic tori of sides 8 and 10. Run `lake env lean TimeVariation.lean` for the six declaration audits.


## Three-state bridge arithmetic

`ThreeStateBridge` enumerates the 27 state triples of a stationary two-step path for the transition matrix with diagonal 2/3 and off-diagonal 1/6 under the uniform law. Lean checks row sums, reversibility, stationarity, positive mass for each endpoint pair, and the centered eigenfunction with values −1, 0, 1 and eigenvalue 1/2.

Dividing by the variance 2/3 gives the conditional bridge error 43/72 and the improvement over the linear predictor 1/360. Dividing the raw bridge and linear errors by the even-slice integrated variance 10/9 gives 43/120 and 9/25, respectively. Lean evaluates the integrated variance from its stated eigenfunction formula. The derivation of that formula and the interpretation as a sweep bound are analytic steps. The four finite-arithmetic declarations use kernel reduction over rational numbers. Run `lake env lean ThreeStateBridge.lean` to print their axiom audits. The [Python check](../sweep_test/bridge_check.py) computes the same quantities independently.

## Periodic transfer trace

`PeriodicTrace` proves discrete log-convexity for a finite double spectral sum with two nonnegative transfer spectra and arbitrary nonnegative weights. With fixed free time m and gap lengths m−s and s, its adjacent values satisfy C(s)² ≤ C(s−1)C(s+1) for 0 < s < m. The weights may contain squared matrix elements of a fixed slab insertion and its common trace normalization. The identification of a Wilson correlation with this finite sum, or extension to a trace-class operator with infinitely many eigenvalues, requires a separate argument. The commutator identity proves that a lag-ℓ second difference equals the same trace sum with each weight multiplied by the square of the difference of the two ℓth eigenvalue powers. Nonnegative weights and spectra therefore give a nonnegative second difference, including when an exterior gap is zero. Run `lake env lean PeriodicTrace.lean` for the four declaration audits.

## Replica switching

`ReplicaSwitch` proves that twice the covariance of two real observables under a finite probability law equals the expectation of the product of their differences on two independent draws. A normalized conditional distribution may attach a decoration to the pair. Summing over decorations recovers the original product law. If an involution preserves the decorated weight and the connection event, negates the source difference on disconnected states and preserves the sink difference there, the disconnected contribution vanishes. The covariance is bounded in absolute value by twice the product of the observable bounds times the probability of connection. A fair-bit example attains the factor two.

The scalar count gives (1+2ρ)/(1−2ρ) ≤ 27/23 when ρ ≤ 1/25. For 0 ≤ q ≤ 1/256 the resulting factor 56·q·2·(3/2)·(1+2ρ)/(1−2ρ) is at most 567/736 < 1. Constructing the switch, proving the Wilson activity and connectivity estimates, and extending finite sums to compact-group integrations are separate analytic steps. The module also proves invariance of any event mass under a weight-preserving involution. If a split face implies either a bad event after switching or one of seven fixed mixed events, the mass of the split is at most d+7h given the original bad-event bound d and a bound h for each mixed event. The events may overlap. Run `lake env lean ReplicaSwitch.lean` for the eight audits.

## Escape time for aligned updates

`EscapeTime` proves a scalar comparison for a sequence with initial value s(0) ≥ 0 and update bound s(i+1) ≤ s(i)/(1−cs(i)), with c ≥ 0. The proof establishes positivity of each required denominator and gives s(j) ≤ s(0)/(1−jcs(0)) whenever jcs(0) < 1. If s(0) > 0, doubling requires jcs(0) ≥ 1/2. Applying this estimate to a particular sampler requires a separate proof of its one-step bound. Run `lake env lean EscapeTime.lean` for the three audits.
