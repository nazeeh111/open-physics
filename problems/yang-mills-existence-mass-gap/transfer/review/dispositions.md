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

## Locality after one observation

* **P1. Kernel branches.** Accepted as an application dependency. The straight observations are self-contained. For the particular November choices the source provides both a uniform existence statement in [Axial.viable](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/Branch/Pick.lean#L136-L142) and a witness at each period and stage via [Levels.blocks and BlockControl.branches](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L111-L126). The paper uses the latter when a represented history is specified. I compared the relevant source files to their versioned manifest and read the declarations. I have not rebuilt that external development.
* **P2. Physical limitation.** Open. The calculation with a Gaussian line verifies the separation between conditional and unconditional rates. The new local estimates do not control the correlations left in the observed links. The independent readings and the Lean arithmetic cover only the parts described in the papers and verification guide.

## Central defects and refinement

* **L1. Coarse three-cell interiors.** Accepted. The projection rule must register individual contributions even when they cancel. The marking instruction now covers every fine face in the full subdivision of each coarse three-cell and charges all incident coarse four-cubes. This adds at most a fixed multiple of the fourth power of the block ratio per cube. The new [interior example](../checks/lifts.py) places a face at (4,4,4,0) with spacing nine. Both three-cell contributions project nontrivially. They cancel in the sum. A test of the two-dimensional coarse boundary alone misses both.
* **L2. Global flux.** Retained the distinction between closed and exact cochains. The periodic example in the same script retains odd flux through a section after subdivision. The correction needs only closedness on the whole grid.
* **L3. Scope of conditional separation and the physical endpoint.** Agreed. The proof uses marginals of actual samples, and does not assert uniform conditional decay over every specified reading at an intermediate scale. The first rate, physical matching and common-theory assumptions are separate. The Lean implication uses its comparison and approximation hypotheses explicitly.

## Fixed-lattice test and renormalized words

* **W1. Coupling at the last noise.** Accepted. The original Wilson field uses the tuned bare coefficient at the finest index. Every transition to level $i$ uses the coefficient at $i+1$ as specified by [History.Transfer](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L205-L218). The introduction now states both conventions explicitly.
* **W2. General deletion cost.** Accepted. At the intermediate level the polynomial loss per changed link fits the estimate of the marked comparison with slack. The substitution and the density estimate are now specified in Section 2. No part of the argument asserts that a fixed observation law already has the required rate.

## Gauge components and vacuum spectrum

* **G1. Terminal errors and the upper end of the stopping interval.** Accepted. Section 4 now stops testing at the last level for which the modified data exist, continuing to the terminal level if needed. The probability argument only needs levels at or below three quarters of the cutoff index. The displayed estimate handles the fourth root of the exception under the full growing moment bound and summation.
* **G2. Source of marked convergence.** Accepted. The fixed-period theorem and its continuum refinement apply to the unconditioned products of microscopic insertions. The marked conditional ratios come from the additional estimates and extractions in [the word comparison](../paper/words.tex).
* **G3. Fourier sign.** Verified against [the actual characteristic function](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean#L126-L131) at the [November mathlib revision](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/lake-manifest.json). Section 5 now evaluates it on a point mass. This check is separate from compiling the upstream library.
* **G4. Remaining question.** The high-energy asymptotic admits both gapped and gapless spectral tests. A positive rate for the retained interacting law and the full short-distance identification remain open.

## Resampling Wilson fields

* **B1. Domain of the strong-coupling estimate.** Accepted from both reviews. The law now explicitly takes $\beta_{P,N}\ge0$. Substituting $-\log 4$ in the earlier expression gives $\tanh\beta=-15/17$ and $q=-15/272$, which cannot bound a norm for odd powers.
* **B2. Uniform second moment estimate at small inverse coupling.** Accepted. At a fixed regulator a centered bounded function has finite summed oscillation. If its spectral measure for the resampling operator had positive weight above $q$, the exponential power estimate would fail along the positive integers. Density therefore gives the operator bound for all centered square-integrable functions. The proof in the paper now uses that bound before varying the cutoff.
* **B3. Scope.** The two physical charges must act on all compact words. The factor $\ell^8$ measures the square of a dimension-four stress in physical units. The update count has no units of physical time. The history, charge and common reconstruction assumptions are external to the six formal calculations. Neither the finite ring nor the strong-coupling example verifies the required upper bound on the continuum trajectory.

## Local lifts through a finite normal subgroup

* **P2. Test growth and remaining area.** Accepted from both reviews. The finite estimate contains the loss from all exterior areas. The argument transferring growing observables had made that loss implicit. It now requires the actual error bound times the product of norms to vanish. A fixed positive fraction of each plane left outside suffices at fixed physical aspect ratios for the stated subexponential cost. The scaled sign loop in §5 tests why the condition matters. I verified that the complementary filling uses 536 distinct links at side 32.
* **P3. Long rectangles.** Accepted. The abstract now specifies fixed aspect ratios. The paper gives the binary flatness example in full and the [checks](../checks/planes.py) compute the ranks and separation between the means by exact arithmetic. The relevant error sums over planes.
* **P4. An odd temporal seam.** Accepted. The proof for an odd number of slices now integrates the opposite crossing by the positive one-step transfer. Conditional independence across two fixed slices is used only in the even case. A two-state transfer at length five gives a strictly positive conditional determinant at the seam.
* **P5. Physical scope.** The modified action has independent link marks in the prior. The comparison preserves all given local fields of the quotient and bounds the extra directions. It gives no decay estimate for the quotient itself. A change of the line observables is exhibited explicitly. The identification of perturbative color factors presupposes use of the same spacetime renormalization prescription.

## Complementary Wilson squares

* **C1. Local probabilities and gauge integral.** The two reviews identified no consequential error in the assigned steps. The projection bound uses positivity of kernels for traces of integer powers. The rooted orbit calculation uses injectivity even on the shell where the cutoff is differentiated. The determinant trace is expanded into terms of bounded rank.
* **C2. Interaction term.** The centered-square calculation charges all four differentiated cutoff terms. The least remaining power before scaling is $58/28>2$. The signed-triple calculation and the contraction of the two colors agree with the finite test. The separate [formal algebra](../formal/Crossed.lean) keeps an explicit remainder in each integration.
* **C3. Classical minimum and free box.** The potential is fixed at every vertex of both sources. The shifted currents in the [integer calculation](../checks/crossed.py) remain divergence free and yield the identical combined coefficient. A test in the free box does not estimate periodic errors.
* **C4. Range on a torus.** Accepted from both directional reviews. The general theorem now specifies integral $y$, real $1\le r=\lvert y\rvert\le\varepsilon^{-1/4}$ and $N_i\ge 200R$ for the Gibbs estimate. Periodically equivalent displacements can have different infinite-lattice coefficients. The coefficient itself has a uniform angular expansion as $r$ grows without the Gibbs restriction.
* **C5. Directional calculation.** The two independent angular checks agree with the first-order lattice expression and the two harmonic degrees. The residual is charged both against the explicit approximate inverse and against its own Green potential. The [ray check](../checks/tilt.py) includes displacements on both sides of the cone. None of these self-contained short-distance tests excludes small positive physical energies.

## Two finite observations and the thermal spectrum

* **R1. Temporal links.** Accepted from three reviews. The transfer path fixes only spatial slices. Each temporal plaquette uses time links of just one step. The conditional law therefore factors over the steps and uses the two adjacent slices at each. The extra endpoint fits the specified margin.
* **R2. Affinity estimate.** Accepted. Given the centers under the product of stationary segments, the two crossing weights are independent with the same conditional distribution. Conditional interpolation between moments of orders one half and two improves the squared thickness cost to $2(1-W(t)/W(t-4wa_N))$. Both the direct argument and the [finite calculation](../checks/records.py) agree with this stronger form.
* **R3. Pinned and unpinned inputs.** The cited proof has a variation estimate for the revealed nontree positions, which are deterministic sets evaluated at their random values. The claim does not require a bound uniform in those values. The paper gives the extra condition on groups where this estimate is unavailable. The reader can compare the one-step square-root argument in [the grid note](../investigations/gauge-channel.md) with the change of periods and reconstruction through all finer indices.
* **R4. Physical interpretation.** Length comparisons use one fixed bare coupling. The data processing inequality and the two-sided comparison make different uses of the thickness. Recovering a list of thermal probabilities does not by itself put it below the stated threshold for distinct samples. That estimate, physical matching and the field identification remain separate challenges.
* **R5. Binary measurements.** Added the reviewer's three-state test to the article and the exact checks. A strictly positive table with rank-one covariance can have a full-rank entrywise root with negative determinant. The proof needs operator positivity of the original heat kernel. The product of many signs separately tests the need for a trace estimate to control total tail mass.

## Shifted boundaries

* **E1. Normalization.** Accepted from both readers. Both error masses are bounded relative to the ordinary partition function. For a statement about the shifted probability we need a lower bound on the ratio of the integrals. The abstract and theorem discussion now give the normalization and the fixed-length qualification on the physical exponent.
* **E2. Flat fields.** Accepted. Perfect decoding of the flat example uses nonatomic Haar measure. The example now explicitly assumes positive dimension. The separate finite-group check uses a different model and tests the period exchange. Its two integer traces agree with the independent enumeration.
* **E3. Conditional criterion.** The analytic order argument and the dyadic changes of lengths were checked against the cited finite-size result. The finite readings require a joint simulation estimate. The physical conclusion requires its separate matching and field hypotheses. Neither the trace bound nor the ability to distinguish the two covers establishes the required upper bound on the odd spectral weight.
