# Verification and scope

**The full problem is open.** A theorem in a specified model, a conditional implication and a numerical pilot are recorded separately. None of these checks is an award, human peer review or an arXiv submission.

## Checked inventory

The snapshot includes 177 standalone AMS articles, 3103 rendered pages, 621 finite control programs, and 1135 local axiom reports across 146 Lean files. The eight earlier articles and historical experimental data retain their original scope.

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
