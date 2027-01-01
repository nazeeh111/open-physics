# Lean 4 coverage

Use Lean and mathlib 4.19.0 with the checked-in manifest. From this directory run

```sh
lake exe cache get
lake build Q733
lake env lean -DwarningAsError=true Acceptance.lean
```

The first command obtains compiled dependencies and may be skipped with a matching cache. The acceptance file prints the types and axiom dependencies of 694 declarations. The checked build used only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. There are no admissions, new axioms or native decision procedures in these proofs. Small finite identities use kernel reduction.

## From complex columns to spin reversal

[Pauli](Q733/Pauli.lean) uses seven binary digits for a basis vector, and two such strings for a Pauli label. The operator `W (a,b)` acts by a sign followed by a binary translation. It is the real representative \(X^a Z^b\). Multiplication by \(i^{|a\cap b|}\) gives the Hermitian representative, which has the same scalar-compression test up to the corresponding phase. The file proves the multiplication, conjugation and Fourier inversion formulas on the full matrix space.

[Harmonic](Q733/Harmonic.lean) proves the ordered two-site eigenvalue sum, the parity rule for spin reversal, and the three cases of `eigen_eval`. In [Transfer](Q733/Transfer.lean), `spectrum` applies the calculation to arbitrary operators. Summing over both orders of a pair gives twice the channel in the paper. The eigenvalues of the spin-summed map are 768 at the identity, 256 at weight two and zero elsewhere.

[Code](Q733/Code.lean) takes three orthonormal complex columns and scalar compressions of the weight-two Paulis. From these hypotheses alone, `spin_pairing` proves the vanishing weighted pairing with the spin-reversed code. If the weight-two scalar values are zero, `pure_orthogonal` proves that every column is orthogonal to every spin-reversed column. The choice of phase for spin reversal leaves these zero pairings unchanged. Neither result requires weight-one assumptions.

[Incident](Q733/Incident.lean) derives a lower bound of $3/2$ on the weight-two spin-reversed mass meeting each given site from the complex columns and all 210 scalar compressions. It proves the split channel identity on all Pauli labels and applies it to the physical projector. The strict improvement to $1.50064$ uses the separate rational certificate in [stars.py](../checks/stars.py).

## Full dimension bounds and every one-test deletion

The following results use rectangular complex matrices on the seven-qubit space. They have no enumerator or spectral assumptions.

- [Labels](Q733/Labels.lean) and [Support](Q733/Support.lean) enumerate the one-site and two-site operators and recover their representations from their weights.
- [Weights](Q733/Weights.lean) computes the eigenvalues of the weighted conjugation map. [Physical](Q733/Physical.lean) proves the trace, compression and positivity identities. [Bound](Q733/Bound.lean) proves `all_tests` and `all_but_one`, bounding the dimension by three and four respectively. `weight_two_tight` forces zero trace and squared Frobenius norm four for a two-site exception at dimension four.
- [Graph](Q733/Graph.lean) evaluates the compression of any Pauli on a graph basis. [Examples](Q733/Examples.lean) uses this formula and a binary syndrome to prove the isometry and every retained test for two explicit four-column examples. The scale is \((1+\mathrm i)/16\), the same normalization as \(1/\sqrt{128}\) up to phase.
- [Rename](Q733/Rename.lean) and [Rotate](Q733/Rotate.lean) prove covariance under site permutations and changes of Pauli axis. [Deletion](Q733/Deletion.lean) proves `maximum_after_deletion` for every label of weight one or two, including existence of four columns that fail exactly that test.
- [Lower](Q733/Lower.lean) provides three columns for each reduced list, an explicit two-column code for the full list and `two_or_three` for the full maximum. The stronger result in [Triple](Q733/Triple.lean) proves that a three-column subframe can be chosen to fail exactly the deleted test. If every three-column section through the first column passed it, the entire four-column matrix would too.

## Error spans and omitted Pauli tests

[Extension](Q733/Extension.lean) works with the physical four-column matrix in a supplied eigenbasis of the omitted single-site compression, up to a phase of modulus one. It proves the weighted Pauli estimate by scaling columns by $\sqrt3,2,2,\sqrt3$ and obtains $8g^2\ge1$ for the middle half-gap. Both signs of the outer mean are covered.

[ExtensionGeometry](Q733/ExtensionGeometry.lean) proves the two intersections in complex dimension four and rules out a scalar quadratic form on a three-plane given the strict middle gap. It also proves the two-dimensional real inequalities for outcome amplitudes and the $0.0803$ probability consequence given the projection comparison and gap.

[ErrorSpan](Q733/ErrorSpan.lean) extracts an orthonormal family from a large kernel. Given the indicated transition inequalities it derives the rank bounds for a linear map collecting identity and error coefficients, as well as the scalar comparison for the eigenvalue estimate.

[ErrorSupport](Q733/ErrorSupport.lean) proves the physical Pauli product and ordered two-step identities. It obtains the rank-124 conclusion for the analysis map given the exclusion of five orthonormal missing vectors. It also checks the triangle estimate, the final sign of the two stored integer totals, and scalar implications for the spectral bound. [SupportForms](Q733/SupportForms.lean) proves positivity of the one- and two-swap expressions from the stated contraction identities.

The [paper](../extension/extension.pdf) supplies the eigenbasis choice, compression and projection identifications, the probability comparison and the min–max arguments. The [external integer certificates](../extension/checks/README.md) prove the stronger gap and the transition inequalities. Constructing the moment arrays, deriving the contraction identities on the supporting spaces, verifying all the individual rows and recomputing their integer totals remain outside Lean.

## Single-error spectra and local symmetries

[GramAxes](Q733/GramAxes.lean) and [AxisGeometry](Q733/AxisGeometry.lean) prove the real-plane estimates, the determinant identity and the spectral alternative from the stated scalar hypotheses. [GramCubic](Q733/GramCubic.lean) proves the two signed cubic estimates on six residual eigenvalues and the preliminary interval.

[AxisSchur](Q733/AxisSchur.lean) treats both cases of the Schur bound, the fourth-power estimate and the odd sum of seven signs. [OddAxes](Q733/OddAxes.lean) and [AxisInterval](Q733/AxisInterval.lean) assemble the centered cubic and variance arguments. The latter proves the lower endpoint $0.1$ given the stated scalar data, and checks the scalar deductions for the improved error-span estimate.

[ParityFive](Q733/ParityFive.lean) proves identities for the complex conditional maps, vanishing of the complement minors under the indicated hypotheses and the weighted separation argument. [AxisCertificate](Q733/AxisCertificate.lean) checks the four aggregate integer comparisons, the weighted inequality, the overlap estimate and the impurity threshold from the norm bounds.

The [paper](../axes/axes.pdf) supplies the operators, axes, eigenspaces, the relation of the moment data to the physical code and the min–max steps. The [integer programs](../axes/checks/README.md) construct and verify the signed coefficient arrays and their norms. There is no end-to-end Lean proof of either theorem.

## Transversal groups

Five modules add 40 checked declarations. The [acceptance file](Acceptance.lean) also combines the finite averaging and norm arguments with the order-four contradiction at the physical dimension.

- [GateAction](Q733/GateAction.lean) lifts scalar compression to the physical projector and computes the trace in a sector. It proves the zero row and two-row Gram implications, and shows that a scalar commutator of logical involutions is one using both its square and its determinant.
- [GateWeights](Q733/GateWeights.lean) checks the scalar order-three calculations, the minority-pair polynomial, the weights of the two layers and the forced zero-string probability of 1/18 under the stated moment hypotheses.
- [GateOrbit](Q733/GateOrbit.lean) proves the squared norm bound of 27 for a finite average of distinct entries in the tensor cube of a rank-three physical projector.
- [GateMargins](Q733/GateMargins.lean) converts the coefficient sums and positivity hypotheses into the three contradictions.
- [GateGroup](Q733/GateGroup.lean) checks consequences of the order exclusions, commutation in an exponent-two group and bounds of eight or four given the logical labels and fiber bound.

The [paper](../orders/orders.pdf) supplies the spectral reductions, the identification and positivity of the tests and the common local basis argument. The [programs](../orders/checks/README.md) verify all finite signed expansions and the assignment of the moments. These steps and the link from the actual tables to the hypotheses in Lean remain outside the formalization.

## Three linear cuts

[ThreeCuts](Q733/ThreeCuts.lean) contributes 19 theorems, bringing the registered total to 694 in 101 modules. The [acceptance file](Acceptance.lean) imports Q733 and ends with eight new typed examples. They include the lower bounds on the kernels of maps from eight to three and from fifteen to nine dimensions, a tangent dimension bound, a four-coordinate wedge relation and a trace identity for three off-diagonal factors.

The file also checks the decomposition of trace into four products and injectivity of the coefficient map in the simple-factor proof. The specialization lemma uses an assumed dimension comparison. Lean does not establish the physical embedding, the all-degree argument, the modular algorithm, the measurement theorem or the full existence decision. See the [technical supplement](../flags/flags.pdf) for the mathematical proofs.

## Reconstructing qutrit codes

[SpinSpaces](Q733/SpinSpaces.lean) adds 22 theorems. The main result, `quartic_criterion`, treats arbitrary complex triples a, b, c and d, including dependent inputs. It proves the equivalence between vanishing of the quartic in [equation (6.1)](../spaces/spaces.pdf#page=10) and existence of a nonzero traceless three-by-three matrix D with D b = D d = 0 and transpose D killing a and c.

The module also covers the three quadratic retries, scalar identities, the sphere formula, retention in the descending sequence and numerical implications of the spectral and projection inequalities. [Acceptance](Acceptance.lean) tests eight applications. The physical reductions, polynomial factorization, full reconstruction and spectral inputs are proved in the paper outside this module. The unrestricted code question remains open.

## Pair ranks and cuts

[CutTests](Q733/CutTests.lean) supplies 13 theorems for the [pair and cut paper](../cuts/cuts.pdf). With two independent coefficient rows it proves both directions of the common-root test for an arbitrary family of complex binary quadratics. It includes a zero at infinity. It also proves nonvanishing of the complementary factor, the quartic sign, equal mixed entries, the three-leaf Vandermonde step, the four-equation cancellation, the determination of the three pair entries and the five-site kernel shift. Six applications in [Acceptance.lean](Acceptance.lean) check the statements at their use sites.

The geometry of the tensor spaces, passage to a product cut, graph and normalization arguments, rank table and software verifiers are separate. The full pair theorem and the code-existence question are outside this formal coverage.

## Local fields and pair constraints

[LocalFields](Q733/LocalFields.lean) proves 11 algebraic statements in the [field and graph paper](../fields/fields.pdf). The scalar results include positivity of the cleared cubic, the strict rational threshold, bounds for equal costs and the endpoint cases, and the sign needed for concavity. The complex results prove that the first three columns determine a kernel vector given its last coordinate, derive the shifted vector from the equations and force the early layers to vanish. They retain the exceptional case where the final three coefficients vanish. Six separate examples in [Acceptance.lean](Acceptance.lean) use these statements.

The original estimates on seven sites, the operator and analytic reductions, the symmetric tensor arguments, the graph criterion and the verification programs remain outside this module. The current Lean proofs are partial. They do not establish or refute code existence.

## Tensor border rank

[BorderRank](Q733/BorderRank.lean) proves 13 algebraic statements used in the [border-rank paper](../border/border.pdf). They include the doubled-sign count, cubic interpolation on a line, the scaled three-by-three determinant, a choice avoiding the six linear factors, and the contradiction given the complexified determinant implication. Other lemmas concern limits, shears, the exceptional three-equation system, three repeated leaves, the Vandermonde determinant and the allowed weighted layers. Six independent examples in [Acceptance.lean](Acceptance.lean) apply the declarations.

The operator reduction, inertia interpretation, convergence and coverage of the four forms, and the finite rank calculations remain in the manuscript and [exact checks](../border/README.md#reproduction). The Lean file does not establish the full border-rank theorem or decide existence.

## Small spans of local errors

[LocalSpans](Q733/LocalSpans.lean) adds 16 theorems for the [local error span paper](../reach/reach.pdf).

* The algebra of the minimum includes recovery of a pair entry, the inverse jump, and the implication from all one-point deletions with complex bilinear squares. The latter does not take positivity of those squares for granted.
* The four-line equations and independence of the four excitation maps appear with their nonzero and distinctness assumptions. The two-pair equations are separate.
* The seven-site application includes the determinant of the pairing built from two linear forms, the zero scalar conclusion on three columns, the strict field gap and the last dimension inequality.
* Six applications in [Acceptance.lean](Acceptance.lean) check the public types. The general rank and orbit theorems, the derivation of the tensor and operator identities and the interpretations of the scalar hypotheses are proved separately in the paper. See [independent checks](../reach/README.md#reproduction).

## Completing a codeword

[FanoLines](Q733/FanoLines.lean) adds 13 theorems for the [completion paper](../fano/fano.pdf).

* The two polynomial cases use the cubed determinant and the simultaneous zeros on the proportional chart. The circle calculation forces a repeated point under the stated equalities.
* The spinor calculation uses the bilinear null identity and its polarization to prove a zero determinant from the first moments. It includes the exceptional case of opposite coefficients.
* The final scalar equations force the two endpoint probabilities to equal $1/8$ and the relative amplitude to have unit modulus. The last lemma checks the numerical obstruction from an upper bound on the extra directions.
* [Acceptance.lean](Acceptance.lean) applies five of these results from outside the module. The orbit and rank calculations, quantum identities, interpretation of the scalar hypotheses and classification of companions are checked separately in the [paper and programs](../fano/README.md#reproduction).

## Pair spectrum

[PairSpectrum](Q733/PairSpectrum.lean) adds 19 theorems for the [pair spectrum paper](../spectrum/spectrum.pdf).

* Given the local swap equations and three independent pairs of slices, any two solutions of the tensor equations are proportional if the first is nonzero. The proof writes the solution as a traceless matrix acting at one site, then uses the other two sites to deduce commutation.
* The scalar and finite-sum statements include both spectral thresholds, the inequality on three determinants from bounds on singular values, the sum of absolute residuals and the strict contradiction in the outside-pair comparison.
* Five independent consumer statements in [Acceptance.lean](Acceptance.lean) check the expected types. The kernel verifies these applications without additional axioms.

The spin identities, the derivation of the slice equations, the quantum interpretation of the inequalities, the integer certificate files and the Pauli-check cases have separate arguments in the [paper](../spectrum/spectrum.pdf) and [verification programs](../spectrum/checks/README.md).

## Pair marginals and commuting observables

[PairMarginals](Q733/PairMarginals.lean) adds 25 declarations for the [paper](../marginals/marginals.pdf). They cover the following parts of the argument.

* The scalar energy and square bounds, the weighted reference branch, the weighted exterior comparison and each of the five ordinary substitutions in the norm estimate.
* A joint distribution on 128 outcomes given the facet description, the stated slack for each inequality and the vanishing uniform mean of the 28 features. Its pointwise lower bound is explicit. Two laws agreeing on the features give the same affine expectations.
* The scalar deduction that a positive gap excludes a ground state. Four additional consumer examples in [Acceptance.lean](Acceptance.lean) apply the results at independently specified types.

The classification, physical moment identities, signed orbit coefficients and assembly of the common density matrix are outside the Lean proof. See the [exact programs](../marginals/checks/README.md) and the tensor derivations in the paper.

## Pair correlations

[Correlation](Q733/Correlation.lean) adds 26 declarations for the [paper on pair correlations](../correlations/correlations.pdf). It proves the following parts of the argument under the hypotheses in the file.

* Two Cauchy estimates on a weighted graph and the inequality for three singular-value lists give the scalar part of the triangle and determinant bound.
* Two counts of the cross terms imply the factor $15/7$. The cofactor estimate for a sum of matrices, the incidence counts given their multiplicities and the final Cauchy estimate give the scalar part of the bound on the contraction with two triples.
* The nonnegative scalar tests imply the weight comparison given the certificate inequality. The proof of the parameter substitution includes vanishing weights. The product bound then forces purity if all two-qubit marginals factor.

The tensor contractions, incidence multiplicities, physical realization of the Gram matrices and 57-by-37 elimination are not formalized in this module. The [manuscript and exact checks](../correlations/checks/README.md) give these arguments and the integer data separately.

## Four outcomes in a pure code

[OutcomeFour](Q733/OutcomeFour.lean) adds 23 declarations for the [five-outcome paper](../outcomes/outcomes.pdf). These are the parts proved in Lean.

* The phase ratio has modulus one and gives the conjugate square after multiplication by the probability. The two-entry identity, the scalar cancellation in a rotation, the phase split and the spin comparison are proved under their stated hypotheses.
* The lifted cross and square equations hold on an additive group of exponent two. Lean proves when a nonzero coordinate forces an equation on the squares and when a zero coordinate in the lifted system forces the corresponding companion coordinate to vanish.
* The determinant identities explain why a nonzero row is independent of at least one endpoint of a nonzero minor. Lean checks the residual equation on minors, the algebra of isolating a coordinate with integer weights, the incident sums of the pair vectors given their decomposition, and the implication from a factored determinant.

The hypotheses, including the pair decomposition, are explicit. The graph reduction, the physical realization of the local rotations, the branch classification, the actual arrays and the final exhaustive exclusions are outside this module. The [finite proof and independent checks](../outcomes/checks/README.md) supply that part of the argument.

## Five checks on one word

Four modules add 33 checked declarations for the [paper](../nullity/nullity.pdf).

* [NullitySigns](Q733/NullitySigns.lean) covers the extension cost and conditional probability comparisons, including the opposite-sector alternatives.
* [NullityMinors](Q733/NullityMinors.lean) proves the exterior compression with nonzero means, the two possible pairings, the support implication from a nonzero minor, the phase contradiction and a conditional reversal.
* [NullityProof](Q733/NullityProof.lean) proves soundness of a calculus for linear combinations, cancellation and the positive matrix rule. It also checks the sign-average inference.
* [NullityFactors](Q733/NullityFactors.lean) checks the product equality case, the cost of opposite missing outcomes, and matrix and scalar identities for an untouched physical qubit.

The graph classification, matching decomposition, case division, polynomial bases and full computational certificate are outside Lean. The [independent replay](../nullity/checks/README.md) uses a separate C++ checker. There is no Lean theorem deciding existence.

## Measurement support and stabilizer nullity

Seven modules check 50 declarations for the [paper](../sparse/sparse.pdf).

* [SparseSupport](Q733/SparseSupport.lean) checks the conditional two-amplitude rotation, parity probabilities of triples and the size of a fibre of a surjective additive map. [SparseEdge](Q733/SparseEdge.lean) derives the forced mass of one eighth from the six-bit distance moments.
* [SparseAngles](Q733/SparseAngles.lean) proves the four-phase pairing, sector equation and fourth-power reduction. [SparseUnequal](Q733/SparseUnequal.lean) treats two distinct lengths, a repeated term, the binomial after squaring and the strict inequality between two magnitudes.
* [SparseMinors](Q733/SparseMinors.lean) proves the rank and determinant identities, the last two-minor implication and the Plücker relation. [SparseCubic](Q733/SparseCubic.lean) proves the local tensor signs, their product and the pair incidence equations given the vertex representation.
* [SparseSpin](Q733/SparseSpin.lean) checks the product factorization of a two-qubit vector, nonzero local factors, and the phase and rotation identities.

The complete theorems are not formalized. The graph reduction, construction of the charts, exhaustive search, evaluation of each branch and the transport of all physical errors use the manuscript and [independent exact checks](../sparse/checks/README.md).

## Product probabilities

The [paper](../probability/probability.pdf) uses five additional Lean modules. The [acceptance file](Acceptance.lean) checks 42 new declarations and instantiates the two-plane obstruction on a 21-dimensional space.

- [ShellPairs](Q733/ShellPairs.lean) checks complex equalities in the distance-two, four and six cases, including the equality case in Cauchy–Schwarz, a five-site substitution and elimination from the four-site identities.
- [ShellOverlap](Q733/ShellOverlap.lean) proves the implication of the residual inequality, the two integer margins and the passage from the product comparison to a first-layer bound.
- [ShellSpectrum](Q733/ShellSpectrum.lean) treats the exact eigenspaces from the two matrix identities under the given range and kernel assumptions. Two projections of trace two force the fourth trace to be at least 64 at equality.
- [ShellMoment](Q733/ShellMoment.lean) proves the perturbed spectral contradiction. It diagonalizes a Hermitian matrix, bounds the diagonals of both projections and sums two tangent inequalities. There is no orthogonality assumption between the projections.
- [ShellMargins](Q733/ShellMargins.lean) checks the weight identities, perturbation estimates, error allowances and strict Rayleigh and fourth-trace margins from the stated scalar inequalities.

The passage from error detection to the layer vectors, the matrix expansions and the construction of the two planes are in the paper. The [independent integer checkers](../probability/checks/README.md) handle the large coefficient lists outside Lean. The complete probability theorem has not been formalized.

## Classical distance in a codeword

Four modules add 19 declarations. The [acceptance file](Acceptance.lean) instantiates the rank argument with 128 physical coordinates and eight diagonal columns. It also instantiates the Bessel argument with fifteen errors on each of two vectors.

- [HammingRank](Q733/HammingRank.lean) proves the dimension inequality from two orthogonal lists with the same Gram matrix, even at singular rank. It checks the kernel implication, a rank-one test and two-coordinate propagation.
- [HammingSplit](Q733/HammingSplit.lean) derives the product equation for the two complex coefficients from opposite orientations of a four-point split, including the nonvanishing steps.
- [HammingBias](Q733/HammingBias.lean) checks logarithms of the modulus equation, cancellation between slices, the change under a bit flip and the equality case from the sums over complementary pairs.
- [HammingBessel](Q733/HammingBessel.lean) derives the contradiction from Hermitian errors, the two orthonormal families and membership of both companions in the error span of a unit vector. It proves the finite Parseval step and applies Bessel's inequality.

The [paper](../separation/separation.pdf) supplies the identification of the Hamming set, the character decomposition, the construction of the witness vector and the eigenline argument for the exceptional class. The [external checkers](../separation/checks/README.md) verify the finite lists and systems. The modules do not formalize the full theorem.

## Individual codewords

Four modules add 31 checked declarations. The [acceptance file](Acceptance.lean) instantiates the diagonal comparison at the physical dimension. It also combines the exceptional linear equations with the probability bounds and tests the middle-row argument on three summands.

- [SparseMass](Q733/SparseMass.lean) checks the two energy budgets, scalar dual and reciprocal bounds, and the parity comparison giving the four-clique implication under the stated bounds.
- [SparseDirection](Q733/SparseDirection.lean) relates diagonal compression to weighted sums on the 128 physical strings. It checks a scaling identity for zero equations and finite sums in the separation argument.
- [SparseRatio](Q733/SparseRatio.lean) checks complex elimination in the exceptional support, the ratio identity, the probability contradiction from the stated estimates and propagation of zeros.
- [SparsePure](Q733/SparsePure.lean) proves the scalar probability limit, the weight implication at saturation, the middle-row cancellation, the odd-parity implication and the cell and incidence inequalities.

The [paper](../support/support.pdf) supplies the geometric and measurement arguments, including the reductions to finite lists. The [external verifiers](../support/checks/README.md) perform the searches and check the actual integer certificates. The connection of these computations to the hypotheses of the Lean lemmas remains outside the formalization.

## Balanced cuts

[CutWeights](Q733/CutWeights.lean) derives the exact dimension-three weight identity and the weight-four identity directly from the complex columns and the low-weight tests. It treats an arbitrary unit logical input by composing the encoding with a one-column isometry. [CutMass](Q733/CutMass.lean) counts the supports contained in each cut and proves the following bounds on the Pauli sums $q$.

| Reduction | Number of sets | Strict bound |
| --- | --- | --- |
| Individual word, triples | At least 1 | $q<1/3$ |
| Pure code, individual word, triples | At least 7 | $q<1/4$ |
| Normalized projector, four sites | At least 2 | $q<1/3$ |
| Pure code, normalized projector, four sites | At least 8 | $q<3/13$ |

The two general estimates take the indicated numerical bounds from the three-copy certificates as inputs. The pure estimates assume zero first and second Pauli masses, with the pure encoding estimate also taking the zero spin overlap as input. The identification of the sums with reduced purities, the eigenvalue argument for singular reductions and the resulting rank bounds remain paper proofs.

## Conditional parts of the proof

| File | Formal conclusion | Inputs left to the paper and the exact checkers |
| --- | --- | --- |
| [Cubic](Q733/Cubic.lean) | The additive formula, total squared norm $9/5$, orthogonality propagation and upper bound $27/80$ | Symmetry with zero diagonal, vanishing sum, total ordered squared norm 18, total row squared norm 45, the projection inequality and the initial orthogonality |
| [PlaneGeometry](Q733/PlaneGeometry.lean) | Selected algebraic deductions in the square, path and two-path cases, including the final coefficient comparison | Reduction to the three cases, projection identities, polynomial eliminations and positive tests |
| [CutRank](Q733/CutRank.lean) | The matrix rank inequality for three pairs of rectangular matrices and its rank-twelve consequence for the four-qubit cut | Identification of the spin-real coordinates with the even Pauli tests. The additional estimate using the largest word rank is proved in the paper |
| [EvenMass](Q733/EvenMass.lean) | The rank interval, interpolation for the spectral variance and a counting implication from pair inequalities | Exact bounds for the second and third moments, the purity and rank inequality, and the pairwise lower bounds. The stronger counts use combinatorics in the paper and checker |
| [Split](Q733/Split.lean) | The split enumerator identity and the incident bound | Identification of the physical masses with the transform rows, nonnegativity and detection |
| [Exterior](Q733/Exterior.lean) | A nonzero alternating matrix from two orthonormal columns and a contradiction given an exterior-square certificate | Graph reduction, coefficient identities and the superposition cases |
| [Spectral](Q733/Spectral.lean) | The projection estimate and finite-sum spectral contradiction from the listed moment and eigenvector bounds | Physical spectral decomposition, real-direction construction and the rational three-copy tests |
| [Relaxed](Q733/Relaxed.lean) | The enumerator balance for general dimension, exclusion at dimension at least five and equality conditions at four | Enumerator hypotheses for this alternative calculation. The direct physical proof above discharges the bound independently |

The auxiliary `bloch_forces` lemma proves a scalar fact about the three Bloch coordinates. The two-dimensional stabilizer calculation uses the separate integer verifier [subspace.py](../checks/subspace.py). The graph enumerations, moment certificates and example matrices are verified by [the Python suite](../checks/run.py). This is a partial formalization. It gives no decision on the existence question.

## Physical symmetries

[Orbit](Q733/Orbit.lean) gives the matrix compression identity for two translates, the contradiction when the projected matrices span the identity on the projected space, the six-bit distance formula for the antipodal indicator and the central commutator argument using the homomorphism property of a perfect group. [Quartic](Q733/Quartic.lean) proves the two rearrangements of complex quadratic forms on tensor products, and the scalar signs and contradiction used with the certificates.

[Winding](Q733/Winding.lean) proves the obstruction to extending a nonzero-frequency boundary loop through a nonvanishing homotopy to a constant. Its proof propagates a continuous logarithm on a compact parameter space. It also proves the two-row kernel implication at a zero of the determinant. The identification of the coordinate functions and the special unitary rotations is in the manuscript.

[Signs](Q733/Signs.lean) proves the quadratic form error bound for entrywise perturbations, one elimination step with a rounded Schur complement, the row error estimate on a kernel and the three-factor mixed test given its Gram and sign hypotheses. It also proves the extension of real sign tests to complex vectors with real constraint matrices. The finite tables, their spin decomposition and the classification of the lifts use the paper and integer checkers.

## Conditional isometries and spin rank

[Conditional](Q733/Conditional.lean) proves a quadratic kernel identity for even strings and recovers the scaled four-by-three isometries from the stated sign relations and moments. It gives the trace and quadratic identity for each complement. Its support estimate gives at least thirteen strings from Parseval and the budget. The stronger conclusion of sixteen uses the three-copy calculation in [rowfull.py](../checks/rowfull.py).

[Twirl](Q733/Twirl.lean) bounds the fourth moment from a nonnegative overlap, its upper bound and its first moment. It proves the weighted contradictions for the six-site parity and missing-string certificates given the finite input inequalities.

[SpinBlocks](Q733/SpinBlocks.lean) proves the polarized trace identity on arbitrary complex symmetric coefficient matrices. The variance and first variation follow for the displayed logical blocks. [SpinRank](Q733/SpinRank.lean) proves the scalar profile and reserve estimates by polynomial inequalities. It checks the rank contradiction given the Gram, site, spread and certificate bounds, and the three pure rank implications given the centered norm estimates. The construction of the blocks from a code, the matrix estimates and the three-copy certificate rely on the manuscript and [spinrank.py](../checks/spinrank.py).

## Measurement and recovery

[Response](Q733/Response.lean) and [ReadBase](Q733/ReadBase.lean) work with the physical operator of a traceless logical variation. They give the split Pauli expansion and the conjugation eigenvalues. [ReadWeights](Q733/ReadWeights.lean) evaluates those rows and applies [Tomography](Q733/Tomography.lean) to prove all nine lower bounds for a unit variation, given the specified spin estimates. The eigenvalue comparisons and the scalar identity for passing from two-planes to general directions are included. Deriving all the spin estimates from the finite measurements on the two projectors uses the paper and the exact checks.

[FiveRead](Q733/FiveRead.lean) and [LastPair](Q733/LastPair.lean) prove scalar implications of the trace, overlap and two-plane inputs for two erasures. [Balanced](Q733/Balanced.lean) treats the six-eigenvalue estimate, the spectral tail from two moment conditions, and the purity equalities and contradiction for a hidden plane. The classification of singular three-dimensional matrix spaces and its application are in the paper.

[Erasure](Q733/Erasure.lean) checks the scalar response estimates, the count of weak pairs from a local budget, edge counts under the incident bounds, and the two extremal cycle estimates. [Saturation](Q733/Saturation.lean) proves a spin-channel energy identity and the saturation implication from the stated pairings and orthogonality. The identification of a missed plane, construction of the auxiliary vector and the numerical inequalities supplied by the three-copy calculations remain in the manuscript and integer checkers.

[Recovery](Q733/Recovery.lean) proves the squared eigenvalue sum bound at fractional trace, the finite Cauchy–Schwarz estimate, the five fidelity comparisons and the existence of a large Pauli mean gap. The hypotheses include the appropriate spectral, matrix and certified response estimates. In the four-site pure case this file checks the response bound $0.877$. The smaller $0.850467$ in Corollary 7.2 follows by a separate spectral argument in the paper.

[FourCopies](Q733/FourCopies.lean) proves the weighted remainder contradiction for arbitrary finite lists given the trace, squared norm, positivity and integer residual bounds. The physical orbit reduction, tableau evaluation and construction of these lists remain outside Lean.

## Approximate compression and Pauli checks

[Proximity](Q733/Proximity.lean) proves the sector decomposition of a complex compression, linearity of centering, nonnegative probabilities summing to one for a complete orthogonal resolution and the weighted norm comparison given the indicated norm bounds. The scalar estimates cover the energy comparison, the approximate weight simplex, an upper bound from the two blocks of a Pauli and the sum over sixteen character projectors given the indicated trace inequalities.

[ProximityBounds](Q733/ProximityBounds.lean) enumerates the six long count patterns from the ordering, commutation and weight hypotheses. It proves the single-check estimates separately at weights one through four, the joint estimate for the five pairs of energy bounds and the strict implications at zero error or zero leakage. The estimate for weights one through three uses polynomial inequalities at the two ends of a closed interval.

The [companion paper](../leakage/proximity.pdf) supplies the physical classification, rank and trace arguments, and the meaning and positivity of the moment forms. The six [integer witnesses](../leakage/README.md) provide inputs to the Lean comparisons. Lean does not read those files or formalize the full theorem about arbitrary encoders.
