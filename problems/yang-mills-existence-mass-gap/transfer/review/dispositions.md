# Decisions after independent challenges

The finding identifiers refer to [the reader records](records.md). A successful check in this file concerns its named statement. The open mathematical estimates are listed separately in the research documents.

| Findings | What changed and what survived |
|---|---|
| L1, S1, P1 | The weak-coupling local hypothesis in the original formulation has now been disproved for a class of central quotients. See the magnetic paper. Its logical implication survives. The paper on components tests only the positive part of the local operator, and the coupled-wall paper allows multiple low thermal levels. Both new dynamical tests remain open. |
| L2, L3 | Integer buffer lengths and positive-Haar cells are required. Additional certificate null vectors are allowed. The two alternative tests state their distinct enlargements. |
| L4 | The original variance proof formalizes the Hilbert-space comparison. Two adjoining plaquettes with separate incidence indices were added to the exact checks. No formalization of the Wilson integrals is claimed. |
| S2 | The slab argument gives a third color at a distant site on an odd circle. Any interval version requiring an envelope must recompute the gain after replacement. |
| S3, S4, I2, I3 | Matched conditional averages must use common placements, translations compatible with the output field, the correct independent forward randomness, and bounds uniform through the required limits. Separate finite-frequency comparisons use the stipulated common momentum sequence. These requirements are visible where the implications are stated. |
| G1, G2 | The large-holonomy alternative accounts for different squares changing at different times. Reverse normalized factors use transpose. |
| I1, I4 | The semiclassical limit at fixed spatial side in lattice units stays separate from continuum tuning. The short chains and even-volume arguments carry their geometry restrictions. |
| B1, B2 | The vacuum assertion identifies a line, not the size of the full Hilbert space. The complex cross-term control in checks/adversarial.py rejects the wrong index order. |
| D1–D3 | The global weight comparison includes the ultraviolet assumption. The additional same-unitary argument, including left extension of words, is in the first section of the Ward note. The interacting angular comparison, the compact smallness test and the cumulative gain are still open. |
| P2, P3 | The first paper gives the name of the combined review theorem and uses the separate matched run only for its own application. It now fixes the common lower bound, the minimum period and the range of the total-variation tolerance. The pressure proof is a separate human-readable implication from named input theorems. |
| P4 | The independent acceptance file expands the matrices, graph inverse and least positive spectral point. The complex sign, ratio and vacuum countertests are recorded in the checks and challenges. |
| T1 | The diagonal argument in the pressure note now states product measurability of all densities and functions. |
| W1–W4 | The Ward note uses the total set of planted words, the connected trace pair or an explicit raw difference, and both assumptions about the gapless regime. The modified sign alone remains insufficient. |
| C1–C3 | The local coupling lemma uses the full plaquette-interaction collar, nonempty updates, and integer iteration. A measurable weak limit deals with exact agreement on continuous alphabets. The count paper separates the invariance of the truncated kernel from the behavior of individual features. |
| C4, C5 | Only upward transitions among the low levels must vanish. Downward transitions contribute with favorable sign. Both uses of the distinct-label bound require the stated smallness. |
| F1–F4 | The first paper and finite note now identify the obstruction. The magnetic proof distinguishes exterior averages, removes the cap, gives the explicit failure cylinder and uses direct four-cell dissemination. Checks of magnetic lifts and the diagonal exterior are in checks/flux.py. |
| R1–R3 | The components paper uses the improved overlap, rate and thermal ratio. The invariant flux example is explicit. The interval arithmetic, translation paths, moving-phase and wrong-translation controls are in checks/sectors.py. |

All independent reviews were bounded model-assisted readings, with finite tests where recorded. They do not replace a mathematical proof, independent expert scrutiny, or a complete Lean derivation. The subsequent gauge-channel, crossover and stress-flow manuscripts are research drafts. They do not establish an infrared bound. In particular the proposed sharp upper estimate in the later sections of the crossover manuscript is provisional.

## Later reviews

* A1 and N1 leave the physical construction and actual Wilson bounds open. The direct Lean endpoint takes Hilbert projections, conditional tests and a comparison with the physical sequence. The relative entropy channel and its proof by two passes remain mathematical arguments.
* A2 and A3 specify the two index conventions in the trace and the finite-information step for the family of posterior laws. With infinite input entropy the claimed inequality imposes no restriction. The finite posterior applications are unchanged.
* N2 and N3 require padding only on the outer end of the inserted slab. The proof now states the cyclic trace identity and lists the matching assumptions for the time-only theorem.

* H1, first physical band reader. Section 3 now constructs the physical space from continuous local slice functions with separate gauge invariance. It also proves exhaustiveness of the same band for the optional enlargement by continuous products averaged with simultaneous gauge rotations. The temporal limit uses the original space.
* H2, first reader. The dimensionless small-interaction condition remains incompatible with the weak-coupling tuning. Temporal refinement alone leaves the spatial mesh in place.
* H3, second reader. The orientation in each coordinate plane is fixed by translation. Reversing a loop exchanges its representation labels with their duals. The trace computation now includes the exact shared-edge Casimir variance. The two-square calculation, parity, momentum bounds and long-time asymptotic extend the reviewed argument and were added afterwards.

## Channel, thermal and stress tensor reviews

Three further bounded readings used separate Codex workers with no inherited conversation. The corresponding original returns appear under review_channel, review_cross and review_stress in records.md. The source-level and mathematical checks below are separate from the reader returns.

* Q1, review_channel. The event in which all counts fall on one symbol disproves the original exponent for sublinear sample sizes. Section 10 now uses the minimum of the two exponents and recomputes the weighted row sum. The full-precision results are unchanged.
* Q2, review_channel. Section 3 now fixes the temporal transporter with the links. Section 5 requires positive group dimension for its nonzero centered linear function.
* X1, review_cross. Section 3 of crossover.md now uses the side divisibility theorem, the column lower bound, depth divergence and the logarithmic cost constraint. Both histories contain these inputs. The pertinent declaration checks are included in checks/pressure.py. Section 16 expands the derivative-square proof of the sharper Hessian bounds, including multiplicity at frozen boundary sites. The upper comparison in Sections 13–19 remains provisional, particularly the exchange of the interacting bands in (54). The numerical reconnection check is an arithmetic test.
* X2, review_cross. The sharp lower coefficient concerns short time. Its use of the matched effective action is an explicit input. The distinct ultraviolet calculation in the bare theory permits a massless comparison.
* T2, review_stress. The spectral detection criteria in stress-flow.md still require analytic attachment, local operator, charge and large-time hypotheses. Almost every phase does not identify a specified zero-weight character. A measure class gives spectral detection without determining the value of the mass. No unconditional claim follows from (24) or (25).

## Multiscale probes and finite windows

Two fresh-context Codex readers assessed the same probes packet on different questions.

* M1, check_probes. The full unmarked weight is real and positive. The short signed sum may be complex for the abstract hypotheses. All bounds and tests of its size now use the modulus. The actual quotient still uses the signed denominator. Thirty examples in checks/probes.py cancel an imaginary short part by a long correction.
* M2, check_probes. The hypothesis fixes the pointwise density using the last noise integral, and conditions its independent draws on the earlier inputs and predictions. This justifies evaluating it on a repaired field.
* M3, both readers. The group restriction is now in the opening and the replacement theorem. The hypotheses require common representatives under translation and reflected conjugation. The source checks follow the native insertion through Family.seen to Family.O and the final adjoint convention.
* M4, check_window. The comparison at a fixed period permits oscillation in the cutoff. The corollary uses an outer limit of inner upper absolute errors instead of asserting convergence at every fixed period. The fixed-lag comparison, finite powers and outer root argument use only those upper limits.
* M5, both readers. The four-slice estimate for the actual weak-coupling family remains open. The checks of columns, limiting signs and finite operators do not establish it.

## Ordered correlations and the strip tests

* A1, review_angles. Section 5 of [angles.tex](../paper/angles.tex) now periodizes the compact test on the spatial torus. For sufficiently large period each image is separated from the others. This gives the stated Fourier coefficients for test functions on either side of the coordinate origin. The fixed-frequency limit and the rapid-decay estimate apply to those samples.
* C1, review_collars. [Lemma 2.1 of collars.tex](../paper/collars.tex) now states the stability estimate for the full interval from zero to one. For independent copies the integrand of the variance identity has range two, and the product probability law changes by at most twice the original total variation. The resulting constants give 41 before rounding up to 48. This covers the application to the three-strip test.
* C2, review_collars. The infrared estimate, the common choice of trajectory, matching and totality remain explicit assumptions. The counterexample using a hidden factor is retained. No dynamical proof for the tuned family is claimed.
* The probability computations exercise signed rational Gaussian partials, non-Gaussian conditional regressions, both spatial orders, parity, rare rows and a gapless limit. The strip checks bound a noisy binary example independently. The main results in these notes still require their paper proofs.


## Response to Wilson link sources

* W1, review_cuts. The proof in Section 5 now derives invariance of the joint law of the predicted link matrices from invariance of the output law. Integrating the difference against itself after applying the positive exponential kernel gives a sum of squared tensor moments. Density of polynomials on the compact product proves injectivity. This establishes the use of a rooted forest before the normalized discrete draws.
* W2, review_cuts. The quadratic entropy bound uses the extensive pressure estimate only for its stated volume consequence. That bound cannot imply the stronger tail hypothesis, as the independent noisy signs in Section 6 demonstrate. The finite example uses the order-two gauge group. The SU(2) quadrature is an independent numerical illustration of the rule on a mixture.

## Complex times and thermal volume growth

* J1, review_complex. The real interpolation lemmas specify the unit upper limit on the smallest allowed gap. The large-gap counterexample is excluded by that hypothesis.
* J2, review_stopping. The abstract hypotheses in [probes](../paper/probes.tex) and [complex](../paper/complex.tex) now state the required margin $(h_i+2)/L_{i-1}\to0$. This corrects the abstract statement even for zero locality radius. For the actual schedule, equation (9.1) of the probes paper bounds $\log L_{i-1}$ from below by $J_i^2\log 2$, with $J_i\to\infty$. Thus the additional two steps fit. The growing-list proof still relies on the simultaneous marked coefficient estimate at the stated sizes.
* V1, cooling_new. The Wilson example calls the exact order-two transfer in [prediction.py](../checks/prediction.py). The revised packets for cooling, cuts and probes include it. The replay returns the four values in the [test log](../evidence/tests/cooling.log).
* V2, cooling_new. The PDF checker now compares the actual rendered PDF title to the TeX heading, including line breaks and an optional short heading. It rejected the old PDF with the title of its companion. Rebuilding the corrected source and checking the archive and all page rasters resolved the discrepancy.
* V3. The volume estimate is conditional. In particular no limit of the power-saving expression in [equation (6.2)](../paper/cooling.tex) is established for the interacting theory here.
