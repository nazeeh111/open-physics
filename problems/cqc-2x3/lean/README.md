# Lean 4 proofs for complementary correlations

The [unrestricted preprint](../paper/cover.pdf) has a [partial formalization](Cover.md) in Lean 4. It treats actual complex density matrices and projective measurement tables. The [fair and supporting-plane cases](Sector.md), the [closed small square and the closed cap](Regions.md) are proved for every rank, including equality. The [binary testing formula and entropy estimates](Information.md) and [signed trials](Trials.md) use positive definite inputs where the inverse logarithmic mean is needed. The [combined deduction](Regions.md) uses all ten [small-square proofs](SquareProof.md) and both [cap endpoints](CapProof.md). The [fixed comparisons](FixedComparisons.md) and [discrete checks](RectangleChecks.md) are verified. On [two adjoining rectangles](PhysicalReplay.md) Lean proves the result at every rank with no assumptions on the certificates. The [unrestricted statement in bits](certificates/CQC/GlobalRelease.lean) still requires a proof that the [fixed finite table](Table.md) passes.

The [fixed-data proof](Preparation.md) starts from two complete measurement tables. For two qubit signals paired with specified nonorthogonal labels it determines the exact interval of attainable gaps, orders the two relative signs and proves the optimal coefficients. The 28 modules and 149 reports include a [rank-two pair](certificates/CQC/SignalPair.lean) with a certified information difference between 0.279225257 and 0.279225258 bit. These proofs are independent of the finite cover.

The [matrix reflection proof](Triangle.md) reduces 98 expensive entries to 29 at each leaf of a bounded comparison. The [full matrix decision at 560](https://github.com/nazeeh111/open-physics/actions/runs/53217064412/job/164798825141) uses this method. A row needs a separate disk proof before it can join a selection.

The [least joint cost](Lower.md) of the thirteen simultaneous tests in the 734-row proof is exactly 585 rectangles. The full 1,753-rectangle region has 48 maximal ordered pairs. All eight geometry modules were checked again by kernel replay.

The [optimal selection proofs](Budget.md) give the exact number of rectangles required for any purity disk in the original cover with its central triangle. They also identify the eleven maximal pairs of bias cutoffs for the fixed 599-row region and a [shorter sufficient hypothesis](certificates/CQC/ReducedTable.lean) for the full physical inequality.

The [purity theorem](Reach.md) proves the inequality with an extra term $10^{-10}I_Q I_R$ bits for every choice of complementary bases when $\operatorname{Tr}(\rho_A^2)\le38401/64000$. The [Lean statement](certificates/extended/CQC/ExpandedRelease.lean) requires no numerical premise. The [six-page paper](../paper/reach.pdf) explains the 734 rectangles and works out an entangled rank-two state with qubit purity $3/5$. Earlier proofs cover [599](Selection.md) and [327](CheckedRows.md) rectangles.

The [enlarged region](Filled.md) covers 26 distinct closed rectangles, including the [first seven](SevenRegions.md) and the [band](Band.md). It bounds the gap below by the product of the measured mutual informations divided by 6,400,000,000 in bits. All 26 belong to the [327-row assembly](Hosted.md) and its [734-row extension](Reach.md), which leaves 1,019 rows of the full table. Two separate proofs give [stability at a fair readout](FairStability.md) and [a sharp coherence bound for three orthogonal pairs](Trine.md).

The [sharp readout proof](Readout.md) gives the exact maximum at fixed squared radius and constructs maximizing density matrices, with arbitrary local frames on Bob. The twenty files include 95 declaration reports. The all-rank implications in [StripComplete](certificates/CQC/StripComplete.lean) and [StripRelease](certificates/CQC/StripRelease.lean) use one explicit finite hypothesis. The analytic maximum needs no table checks.

The [qubit measurement proof](POVM.md) establishes the optimal uniform coefficient for relative entropy and measured information. Its 29 modules and 141 declarations use no qutrit certificate. The new qutrit bounds in [Sections 6 and 7](../paper/measurement.pdf) have analytic proofs. They require a common isolated ray only for the conditional states.

The [three-column proofs](Columns.md) complete the product estimate on the whole closed small square, including the origin and every rank. This removes the extra central hypothesis for the unrestricted product estimate in bits. The finite table remains. The earlier [near-equality proofs](Rigidity.md) also give product estimates on the whole closed cap and the seven rectangles. The six-cycle estimate includes zero inputs. The global distance bound and the sharp trace-exponential argument have partial formal coverage.

The [fixed-table result](Fiber.md) includes a Lean proof that any two density matrices with matching tables realize every strictly intermediate gap on the segment between them. The rank throughout the open segment equals the rank of their sum.

The earlier files prove entropy results from spectral and Born data and several scalar estimates used in the [first paper](../paper/complementary.pdf) and [second paper](../paper/exclusion.pdf).

For the two additional modules on squared Hellinger distance and the relative entropy remainder, see [formal scope and reproduction](Roots.md).

For the conditional mean tests and the small-signal estimates, see [the fourth paper’s formal coverage](Signals.md).

For the paired variance estimate, the bias threshold and parts of the uniform estimate, see [the fifth paper’s formal coverage](Biases.md).

For the Jordan product estimate and scalar lemmas near two fair readouts, see [the formal coverage of that result](Central.md).

For the real scalar bound, mixed moment integral and reduction to the vertices, see [the mixed moments paper’s formal coverage](Moments.md).

For the qutrit commutator identity and the deduction from two finite tables with a common supporting plane, see [the marginal tests and their formal scope](Marginal.md).

For the finite-table variance comparison, positive qutrit perturbations and threshold inequalities, see [the one-readout modules](Uniform.md).

For sharp comparisons of qubit information gains, weighted Pauli inequalities and the scope of the two-party deductions, see [the weighted information paper’s Lean proofs](Hidden.md).

For the polynomial sign, the choice of order and the resulting quadratic form comparison, see [the spectral test](Separation.md).

For the real Gram costs, complex phases, binary Holevo loss and the entropy implication with certificate and spectral hypotheses, see [Complex squares](Square.md).

For the odd trial estimates, the scalar bounds, the two rotated rows and the constants in bits, see the [formal statements and remaining analytic steps](Odd.md).

For the real transform inequalities, complex quadratic form, Gram sign, mesh coverage, weighted comparisons and variance bounds in the fourth-power argument, see [the trace estimate](Rotation.md).

For the prior comparison, information balances and the integer test of the orientation bound, see [Binary mixing](Flag.md).

For the trace and entropy bounds and the three strict gap tests under spectral hypotheses, see [Joint spectral bound](Tail.md).

For the purification estimates, see [Near a pure marginal](Lift.md) for the endpoint polynomials, real series argument, projection algebra and leading logarithm.

For the plane reduction, endpoint tests, third eigenvalue estimate and direct sum criterion, see [Complementary correlations on every qutrit plane](Twin.md) for the formal statements and limits.

## Reproduction

Use Lean 4.19.0 with the checked-in manifest. It pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In this directory, with elan available, run

```sh
lake exe cache get
lake build CQC
lake env lean -DwarningAsError=true Acceptance.lean
```

The first command retrieves precompiled mathlib dependencies and is optional for a build from source. The last file imports the public library, elaborates downstream examples including the dimensions two and three, and reports the axioms of the listed theorems. The [recorded audit](axioms.txt) covers 116 declarations. The expected dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. There are no project axioms or admissions. The numerical search and the integer certificates in the article are separate from this build.

## Conventions

In `CQC.Entropy`, a spectral representation consists of an orthonormal family or basis and a finite list of nonnegative real weights. A block of a classical–quantum state uses the eigenvalues **including the probability of the label**. The function `born` gives diagonal weights in a measurement basis, `entry` gives matrix entries, and `table` collects rows. The functions `quantumD`, `classicalD`, `entropy` and `information` use natural logarithms. The functions `bits`, `conditionalBits` and `mutualBits` divide by the natural logarithm of two. In particular `mutualBits` uses the classical Born table.

Zero eigenvalues are permitted. When a relative entropy needs a finite value, the hypothesis `Supported` excludes overlap from a positive eigenweight of the input into the zero eigenspace of its reference. The proofs transport this property to the measured distributions. Empty rows and columns of the square roots are dealt with separately. This prevents using the totalized real logarithm or division to assign a finite value to a forbidden relative entropy.

For the joint-state applications one supplies the bases of the joint state, its pinched blocks and the marginal states. The hypotheses `Aligned` and the specified overlap identities relate these resolutions. For example, the two local block measurements must have the stated common product coordinates. These hypotheses are retained in the public statements. The library does not automatically diagonalize a density matrix or construct the tensor-product identifications.

## Coverage

| Files in `CQC/` | Results and inputs |
| --- | --- |
| `LogComparison`, `Measurement`, `Holevo` | Relative entropy data processing for a rank-one projective measurement, and the ensemble bound in bits. |
| `RecoveryKernel`, `Recovery`, `RecoveryConstant`, `RecoveryMeasured`, `RecoveryEquality`, `RecoveryEnsemble` | The divided-difference proof of the measurement remainder, the constant \(2-\sqrt2\), the two-sided likelihood identity at equality and its ensemble consequences. The ensemble identities require the measured average to match the supplied marginal. |
| `Aligned` | The unit-coefficient loss estimate under nonnegative root pairings, and a bound in bits by the squared sum of absolute row determinants for a binary ensemble and binary measurement. |
| `Phase`, `Cap` | The entropy increase under phase separation from squared Bloch lengths, with endpoints included, and the two-ray and conditional probability estimates for the compressed measurements. The identification with the physical Bloch vectors and the full certificate remain in the paper. |
| `Grouping`, `Flag` | Grouping by equal posterior preserves classical mutual information, including empty columns. Two conditional means per qutrit table reduce the claim to two binary questions. The flag variance, positive-part penalty and determinant reduction are proved as scalar identities and inequalities. The underlying quantum estimates and the determinant sign certificates are outside the build. |
| `Tradeoff` | The logarithmic mean estimate with zero eigenvalues and the weighted qutrit metric implication for positive weights. The covariance splitting inequalities in spectral coordinates are an explicit hypothesis. The rational Gram identities and their interpretation are in the second paper and its ancillary verifier. |
| `Profile` | The relative excess and the necessary ratio test for a strict violation. The information comparison and the crossed estimate are hypotheses. The argument avoids division by an observed information. |
| `Jordan` | An entrywise two-angle estimate and its finite matrix sum, including endpoints. Scalar deductions of the corrected entropy bounds from the norm comparisons, entropy and moment hypotheses of the second paper. The rational certificates and entropy estimates are separate. |
| `Fisher`, `Bias` | The logarithmic mean deficit with zero eigenvalues, the skew trial inequality in spectral coordinates and a duality argument using basis readouts. The qutrit metric and gap implications use the stated quadratic certificate and, for the gap, the earlier crossed estimate with the scalar curvature input. The proofs include both penalties, 23/5 and 467/100, and the zero-variance criterion at unused outcomes. The polynomial identities and their matrix signs are checked separately in Python. |
| `Pure`, `Binary`, `Record` | The pure-state bound from Schmidt data, the binary channel estimates and the result for a state classical on the qubit in any record basis. |
| `Blocks`, `Unbiased` | Entropy comparisons for pinched data, including the CQC bound with a measured-basis diagonal marginal under the stated overlap conditions. |
| `Pinch`, `Cross` | The resolvent comparison, data processing for pinching and the crossed entropy inequality. |
| `Balance`, `Equator`, `Fair` | The reduction to an ensemble with unbiased qubit statistics and the CQC bound with one fair qubit readout for projective measurements on Bob. The two Bob bases need no overlap assumption here. |
| `Born`, `Threshold`, `PlaneSplit` | Qutrit ray and signed threshold estimates in mutually unbiased bases, and the final scalar comparison for the line case. Disjoint qutrit records in one basis have a probability dot product of 1/3 in the other. On the span of one ray from each basis the two other outcomes split the complementary mass equally. |
| `Radial`, `Slope`, `Curvature` | Radial and secant estimates, including the implication from the secant test to a positive Hessian determinant for unequal positive means. |
| `Simpson`, `Quartic`, `Stability` | The scalar covariance argument conditional on the qutrit moment inequality, the quartic bound with its sharp specialization and limiting quadratic estimates. |

For the fair-readout result of Zhang and Qian, see `CQC.Entropy.fair_cqc`. The `Fin 2` and `Fin 3` instance in `Acceptance.lean` spells out the spectral inputs. For the measurement loss, start with `CQC.Entropy.Recovery.measured_gain` and `CQC.Entropy.Recovery.holevo_equality`. The latter yields commutation with each diagonal posterior, including the zero-weight convention.

The paper credits the prior mathematical results used here. The optimization over qubit marginals, the full neighborhood and stationary-point arguments, the multivariate trace inequality and the polynomial verifications are outside this formalization.
