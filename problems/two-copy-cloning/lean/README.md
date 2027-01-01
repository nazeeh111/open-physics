# Lean scope

The development uses Lean 4.19.0 with the mathlib revision recorded in `lake-manifest.json`. Run these commands in this directory. The cache step is optional when the dependencies have already been built.

```sh
lake exe cache get
lake build Cloning
lake env lean -DwarningAsError=true Acceptance.lean
```

[Acceptance.lean](Acceptance.lean) imports the library as a consumer. It constructs the positive eigenvector of the three-class quotient, combines the trace and mixed-form estimates, and applies the residual theorem at the printed constants. [axioms.txt](axioms.txt) records the output of its 1,544 axiom queries. The only dependencies reported are subsets of `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

## Current interval and scope

The full finite-channel theorem below proves attainment of $\tau/16$ and an unconditional upper bound of $0.577956458392242$. The tighter bound $0.57488965882107157466$ uses the [signed comparison](../paper/orbits.pdf) and [independent integer expansions](../certificate/orbits/README.md). Its Lean implication has explicit hypotheses.

- [SignedGame](Cloning/SignedGame.lean) supplies a maximizing sequence, so the implication does not require finite-dimensional attainment of the supremum. [SignedLimits](Cloning/SignedLimits.lean) and [SignedMass](Cloning/SignedMass.lean) give limit and projection estimates.
- [SignedRows](Cloning/SignedRows.lean) and [SignedModel](Cloning/SignedModel.lean) pass from the stated moment rules to the comparison. [SignedTrial](Cloning/SignedTrial.lean) checks the mass window, six strict inequalities and the width. `fromGame` assumes the required subsequence and witness, including the physical word expansion and its agreement with the integer tables. The construction of that witness for arbitrary channels remains outside Lean.
- [ReuseValue](Cloning/ReuseValue.lean) proves the weighted comparison for reuse and checks the uniform qubit and a weighted qutrit example. [ReflectionBounds](Cloning/ReflectionBounds.lean) proves compression and slope inequalities for [Hermitian controls](../paper/reflections.pdf). The physical reduction and global polynomial covers are separate.
- The [fourth-order formula](../paper/fourth.pdf) has a mathematical proof and [exact arithmetic checks](../checks/fourth/README.md). It has no Lean formalization here.

## The cycle and the fixed-state comparison

Two modules check different parts of [Optimal states and responses for a two-copy quantum cloning strategy](../paper/decoders.pdf). Together they add 86 theorems and 47 further declarations.

- [WeightedCycle.lean](Cloning/WeightedCycle.lean) proves the weighted six-edge identity, strict positivity for the fourth slot and the accepted-vector comparison from local column expansions and bounds. The lower test takes the six-column overlaps as input. The conversion of the physical gates to those columns, multiplicities and second eigenvalue are in the paper.
- [ResponseSplit.lean](Cloning/ResponseSplit.lean) derives a mixed-question estimate from equalities of inner products expressing both no-signalling marginals and trace constraints. It combines both mixed and endpoint bounds on the explicit paired state and checks attainment, including at the uniform cubic root. The interpretation of the equalities as channel identities is in the paper.

The consumer applies both modules at the cubic parameter. Their hypotheses concern fixed responses or a fixed input. The comparison with all simultaneous changes remains open.

## Trace comparisons

The [paper](../paper/transfers.pdf) gives a bound for two classes of positive matrices and applies it to the game. Two files add 48 theorems and two definitions.

- [TraceTransfer.lean](Cloning/TraceTransfer.lean) checks the scalar and vector squares, the three quartic comparisons at $0.975$, the payment for matching labels and the last steps of the fourth-root error estimate.
- [TraceScalar.lean](Cloning/TraceScalar.lean) derives the bounds on the parameters from the cubic equation. Its theorem `planeTest` proves the scalar comparison for all trial values at $w=0.211$ and $\lambda=0.975$. The file also proves scalar estimates for a plane, compression and the cube-root error.

The operator arguments, the connection to the game, the two orthogonal expansions, the sharp constants and the matrix rounding constructions are proved in the paper. The [rational checks](../checks/transfers/README.md#check-the-trace-inequalities) are separate from Lean. The unrestricted value remains open.

## Recognizing compatible channels

[ReadoutDilation.lean](Cloning/ReadoutDilation.lean) contributes 22 theorems and two definitions to the proof in [Which channels admit compatible readouts in two-copy quantum cloning?](../paper/realizations.pdf).

* For a pair of columns of equal length, the sum and difference are orthogonal. The angle controls the ratio of their lengths. The block lemmas check the contraction, skew symmetry and action of the proposed extension given its factors.
* The Cayley transform of a skew contraction gives the required isometry and angle estimate under the stated hypotheses. The swap lemmas compute the two compressions.
* The final lemmas verify scalar identities for the perturbation bound and the example, and the dimension count.

These are real inner product space and scalar calculations. The complex matrix completion, existence of the factors, full channel equivalence, optimality of the dimension bound and diamond norm tradeoff are proved in the paper. The [rational certificate checker](../checks/dilation/README.md) runs separately.

## Address measurements and the quarter bound

[Cosines.lean](Cloning/Cosines.lean) adds 26 theorems, four definitions and the address type abbreviation for [Address measurements in two-copy quantum cloning](../paper/cosines.pdf).

* `phases` proves the sign identity in the mixed overlap. `walshNorm`, `walshShift`, `privateChange` and `privateSquares` give the four-address transform, including the factor $1/4$ in the sum of squared norms in Lemma 8.1.
* `reverseBound`, `contribution` and `leakage` prove the Hilbert-space estimates used to control the angle and the mass outside a label. The operator identities and initial norm bound are hypotheses.
* `crossedSquare`, `mixedPositive` and `diagonalEleven` give scalar cell inequalities. `larger` and `robust` prove the last error estimate given the two oriented bounds. `table` and `passToScore` are conditional implications from a positive decomposition to a score bound.

The record construction, the two oriented estimates and the concrete 18-matrix certificate remain outside this Lean proof. The [exact checks](../checks/cosines/README.md) include a separate verification of every coefficient over the cubic field.

## Mixing two labels at question 01

[Pairs.lean](Cloning/Pairs.lean) checks fourteen theorems and the definition of a signed rotation used in [Mixing two labels](../paper/pairs.pdf). The proofs cover both choices of the two summands in the rotation.

* `halfAngle`, `diagonal` and `subtracted` check the conversion of the off-diagonal bound. `inverseFactors` and `eliminate` give the coefficients of the endpoint inverse and the endpoint inequality.
* `signedRotation`, `involution`, `lowerRealPart`, `changes` and `reflection` prove the identities behind the two changes of row. They take the cosine, sine and change of basis as given operators.
* `gramExpansion` and `matrixWeight` allow positive weights supplied by a Gram factorization. `residual`, `margin` and `score` give the estimates used to pass from a matrix bound to the score, under the displayed hypotheses.

The written proof supplies the changes of basis, the rows of the matrix and the equality argument. The [two exact implementations](../checks/pairs/README.md) verify the concrete matrices outside Lean. The hypotheses at 01 remain restrictions on both players.

## Arbitrary fourth-label completions

[Completion.lean](Cloning/Completion.lean) checks fifteen parts of the
[unitary completion argument](../paper/completion.pdf). Both responses
at 10 are free. At 01 the first three labels on each side have
prescribed positions. The remaining positions admit any joint unitary
with that player's spectator.

* `transfer` proves the cross term identity for a common linear isometry.
  `errorPair` and `rowBound` control a symmetric matrix error on vectors
  by the maximum absolute row sum. `pivot`, `rounding`, `netMargin`
  and `clear` check a scaled elimination step, the error comparison,
  the numerical margin and subtraction of a kernel component.
* `projectionDifference`, `recheck` and `cost` transfer the lower
  bound on the retained coordinates to a loss for disagreement of the
  two standard Bell tests. `score` and `sharp` give the normalized
  inequality and its equality conditions.
* `switch`, `oldPositions` and `fourthLabel` handle conservation in
  a column and the earlier case in which some fourth-label mass
  must stay at its original position.

These are conditional results. The [exact verifiers](../checks/completion/README.md)
handle the cubic matrix, null products and positive pivots.
The translation of physical channels to the lists and the classification
of all maximizing mixed rows are paper proofs.

## One unrestricted mixed response

[Routing.lean](Cloning/Routing.lean) checks thirteen parts of the
[proof for a prescribed response at 01](../paper/routing.pdf).
At 10 both players may use arbitrary local responses.

* `endpointConstant` and `cubicParameters` check the operator norm
  constant and the conversion to the auxiliary cubic.
* `conservation`, `polarLoss`, `young`, `perturb`, `cover` and
  `signed` check real inner product estimates. Given the two
  quadratic bounds and the estimate for the change of the response,
  the new comparison is nonnegative. Equality forces zero change
  on both sets of positions.
* `total`, `totalFromLoss`, `polarThreshold` and `separate` verify
  the two numerical budgets. `equalityMass` checks the last zero
  implication for a sum of nonnegative terms.

The physical insertion maps, their polar decompositions and the
construction of the two finite matrices are justified in the paper.
The [two exact verifiers](../checks/routing/README.md) check
the null vectors and signs outside Lean.

## One-sided Bell rechecks

[OneWay.lean](Cloning/OneWay.lean) checks eleven scalar steps in
[the recheck proof](../paper/oneway.pdf). Here $m_A$ is the normalized
mass on which Alice passes alone and $m_B$ counts Bob alone.

* `parameters`, `cubic`, `covered` and `margins` check the parameter
  bounds, the identity from the cubic, the mixed product estimate
  and the numerical margins. `angle` gives a scalar consequence
  of the two bounds on the projection angles.
* `pay` and `opposite` check how much of the negative term is available
  after including the cost of the opposite error.
* Write $m_A=z^6$ with $0\le z\le 1$. The cube root is $z^2$.
  `atHalf` uses the positive scale $z/2$ and `atZero` handles zero by
  a separate argument. Given the estimate at every scale,
  `finish` gives $W-\tau/16+m_B/16384\le14z^2$ and
  `zeroAndEquality` deduces the upper bound and the necessary
  condition for equality at $m_A=0$.

The map from channels to matrices, the spectral decompositions and
the estimates before the choice of scale are proved in the paper.

## Combining signed words of length at most four

[Short.lean](Cloning/Short.lean) contains ten results for the
[revised upper bound](../paper/retained.pdf#page=8). The earlier
calculation treats the two sides of the comparison separately. A
moment on both sides can cost less if its coefficients are combined
before taking absolute values.

* `subtract`, `remove` and `cheaper` justify moving a signed
  term across the inequality, removing the corresponding absolute
  charges, and bounding the joint charge.
* `exactSigns` checks the four strict margins from the
  [two tables](../checks/interval-short.json) by rational arithmetic.
  `masses` and `both` give the statements at every admissible mass.
* `assembled` proves the strict bound $0.57488966429732551$ under
  explicit hypotheses on the moments, the comparison and its finite
  coefficient lists. The [word calculations](../certificate/short/README.md)
  and the reduction from quantum channels to this comparison are
  separate parts of the written proof.

## Retaining thirteen projected squares

[Retained.lean](Cloning/Retained.lean) has 17 results for the
[first projected square bound](https://github.com/nazeeh111/open-physics/blob/d6a348ca52d4a7cf5135ff762283cde61cc91176/problems/two-copy-cloning/paper/retained.pdf). The exact
[integer output](../checks/interval-retained.json) contains both
trial levels and both groups of seven coefficients. All entries are
converted to the common denominator used by `denominator`.

* `projectedSum` and `keep` justify replacing a sum of squared norms
  by its cross terms minus the square of the change.
* `atValue` and `interpolate` handle signed trial equations at the
  unknown value. `signed` bounds an arbitrary finite list of moments.
* `twoMasses` and `four` reduce the comparison to two endpoint masses
  at two trial levels. `numbers` proves all four strict comparisons
  by rational arithmetic.
* `assembled` gives the strict upper estimate $0.57488966817958473$
  under the earlier comparison, the mass and moment bounds and the
  two signed expansions. The channel reduction and the coefficient
  computations for this estimate remain outside this implication.
  The two [integer verifiers](../certificate/retained/README.md)
  check the new expansion separately.

## Formal interval for arbitrary finite channels

The strongest unconditional interval in the kernel is given by `certifiedAnalyticInterval` in [Acceptance.lean](Acceptance.lean). The left endpoint is attained. For the upper bound the proof combines two operator inequalities from [Three questions](../paper/faces.pdf) and the endpoint overlap. It does not use a certificate file.

```math
\tau/16\le\sup\{\text{attainable scores}\}<577956458392242/10^{15}.
```

Here $\tau$ is the largest real root of $t^3-14t^2+47t-26$.

The theorem `certifiedCPTPInterval` in [Acceptance.lean](Acceptance.lean) gives a real number $\tau$, proves it is the largest root of $t^3-14t^2+47t-26$ and proves

```math
\frac{5+\sqrt{17}}{16}<\frac{\tau}{16}
\le \sup\{\text{attainable scores}\}\le\frac{11+\sqrt{65}}{32}.
```

It also proves membership at $\tau/16$ and the least-upper-bound property. The set $\mathrm{cptpAttainable}$ in [Channels](Cloning/Channels.lean) quantifies over all finite nonempty input spaces and all complex density matrices, with a separate local channel for every **full** challenge. Each player can process the two outputs together. The state is chosen once. The two maps act separately and preserve the referee indices.

A channel is specified by the images of the matrix units. [Choi](Cloning/Choi.lean) requires positivity after extension by an identity of every finite dimension and trace preservation on every matrix. The library proves the Choi criterion and constructs a common number of Kraus operators for all four settings. A negative control proves that transposition fails the channel test.

The theorem `Game.cptpScores` identifies this set of scores with the reversible model by equality of sets. The embedding uses the two responses at challenge $00$ and stays fixed for all challenges. For each player and each challenge a unitary takes the embedded basis to that channel's stacked Kraus columns. Tracing both environments gives the output state in matrix-unit coordinates. In the other direction, the private indices of the unitaries supply the Kraus labels.

The theorem `certifiedGameInterval` is the corresponding result in the reversible model. The proof constructs an eight-qubit strategy for the score obtained by Xiang and Patel. It uses Patel’s permutations with the unused columns completed as in the compatibility paper. See [the comparison of sources](../PRIOR.md) for the earlier three-cycle construction attributed to skippyssk. The completed gate is a four-cycle. Its square permutes only the untested output and private bit, so using its inverse instead preserves the mixed test. The [fixed-state check](../checks/score.py) verifies this for all four projectors. As a separate control, assigning the same gate family to both players drops the fixed-state score below $1/2$. The upper comparison is due to [Naig and Fenner](https://arxiv.org/abs/2608.00930v1). The tighter variational bound uses an external certificate, as detailed below.

The lemma `compression_bound` bounds a cross term between two accepting projectors. For a position at which the recipients differ, the corresponding single tests share one referee qubit. Their triple product contracts by $1/4$. The two endpoint challenges allow both positions to be used together, giving $1/16$. The proof combines all six pairs of challenges using a trace inequality that applies to mixed states.

### Weighted questions

[Weighted](Cloning/Weighted.lean) proves equality of the two sets of **vectors of four conditional scores**, keeping one strategy across all questions. The theorem `Triangle.weightedFace` in [FaceRoot](Cloning/FaceRoot.lean) shows that for any $u,v,w>0$ the largest real root of equation (6) of [Three questions](../paper/faces.pdf) at $D=2$ exists and is the maximum of $u p_{01}+v p_{10}+w p_{11}$ over these vectors. The weights need not be normalized. The theorem `Triangle.uniformFace` in [FaceOptimal](Cloning/FaceOptimal.lean) gives $(1+\cos(\pi/9))/3$ for equal probabilities. The two statements require no spectral or numerical hypotheses.

[Disk](Cloning/Disk.lean) verifies equation (8) as a necessary condition on arbitrary unit vectors in the three reversible acceptance ranges. The theorem `Triangle.gameRegion` uses complex inner products with the first slot conjugated. Theorem `Triangle.signedExclusion` rules out the opposite signs in Section 5.1. Theorem `Triangle.gameTwoRegion` permits different unit vectors in the endpoint range. In particular `Triangle.commonExclusion` proves that the two saturated endpoint overlaps of Corollary 4.3 force zero mixed overlap.

The written proof addresses the other triples, vanishing weights, the identification with a largest eigenvalue, general $D$, sufficiency in Theorem 4.1, simultaneous lists, the reduction to two endpoint directions in Corollary 4.3, phase optimization and the sharpness of the four-by-four relaxation. Lean derives the upper bound on the actual game directly using an operator comparison evaluated in the same state.

### Matching the public statement

The matrix convention follows [@paramshah10's public statement](https://github.com/lefttosolve2/open-math-agents/pull/279130). An optional [comparison program](../checks/compare_statement.py) checks the digest of the exact [statement revision](https://github.com/paramshah10/open-math-agents/blob/7f3e43b505c61b965373fd7f618570b1bc3ba221/physics/statements/exact-two-copy-quantum-cloning-game.lean), includes lines 27–113 and proves equality of the two sets of scores by reflexivity. It omits the unfinished declarations in the statement. The comparison imports mathlib's positive-semidefinite matrix definition.

From this directory, after building the library, run the following with GitHub CLI installed.

```sh
lake build Mathlib.LinearAlgebra.Matrix.PosDef
gh api -H 'Accept: application/vnd.github.raw+json' \
  'repos/paramshah10/open-math-agents/contents/physics/statements/exact-two-copy-quantum-cloning-game.lean?ref=7f3e43b505c61b965373fd7f618570b1bc3ba221' \
  > .lake/upstream-statement.lean
python3 -IB ../checks/compare_statement.py .lake/upstream-statement.lean > .lake/Compare.lean
lake env lean -DwarningAsError=true .lake/Compare.lean
```

Both comparison theorems depend only on the standard axioms listed above. The ordinary library build is independent of this optional source download.

## Module coverage

| Module | What the kernel checks |
| --- | --- |
| [Game](Cloning/Game.lean) | All density matrices, local unitaries, both Bell tests and the average trace, including a proof for normalized pure states |
| [Dilation](Cloning/Dilation.lean) | Completion of rectangular isometries, preservation of densities by embedding, and equality of attainable scores for stacked Kraus families and unitaries |
| [Choi](Cloning/Choi.lean) | Complete positivity on finite extensions, the Choi test, trace preservation, and conversions between channels and isometric Kraus stacks |
| [Channels](Cloning/Channels.lean) | Two local maps on arbitrary input bases, the partial trace, both Bell tests, equality of channel and reversible scores, and rejection of transposition |
| [Circuit](Cloning/Circuit.lean) | Inverse permutations on qubit tuples, three classes on the 64 Bell contraction rows, a nonzero input amplitude vector and the row eigenvalue identity |
| [Attainment](Cloning/Attainment.lean) | Trace-one normalization and exact attainment at the cubic score under the matrix definitions |
| [Probability](Cloning/Probability.lean) | Orthogonality of the test projections, joint isometry, the interval $[0,1]$ for every score, and the lower bound on the supremum |
| [Wires](Cloning/Wires.lean) | The single-coordinate and endpoint triple products |
| [Recipient](Cloning/Recipient.lean) | The test on a chosen coordinate commutes with operations on the other player, allowing the use of a common pair of gates |
| [Four](Cloning/Four.lean) | A comparison from the six pairs of projectors to the expectation bound, using positivity and the variance |
| [Original](Cloning/Original.lean) | The complete Naig–Fenner upper bound for all mixed input states, combined with the cubic lower bound on the supremum |
| [Triangle](Cloning/Triangle.lean), [TriangleEvents](Cloning/TriangleEvents.lean) | Operator sum of squares in a common density matrix and the single-test identities for the two triples with both mixed questions |
| [TriangleBound](Cloning/TriangleBound.lean) | Combining the two comparisons, the scalar variance step, and the upper bound for all finite channels |
| [Disk](Cloning/Disk.lean) | The complex disk inequality for three accepted vectors and the signed exclusion |
| [Weighted](Cloning/Weighted.lean) | Equality of attainable four-component score vectors and a weighted upper bound |
| [ThreePairs](Cloning/ThreePairs.lean), [RouteColumns](Cloning/RouteColumns.lean), [FaceVectors](Cloning/FaceVectors.lean) | The five Bell pairings, the decoding columns, extension to unitaries and physical Bell tests |
| [FaceEstimate](Cloning/FaceEstimate.lean), [FaceOptimal](Cloning/FaceOptimal.lean), [FaceRoot](Cloning/FaceRoot.lean) | Normalization, the matching strategy, trigonometric value and largest-root formula for any positive weights on $01,10,11$ |
| [Numerics](Cloning/Numerics.lean) | Reality of the complex traces, decimal enclosures of the cubic score and original upper bound, and the width between the two current bounds to twenty decimal places |
| [Cubic](Cloning/Cubic.lean) | A root in the stated interval, maximality, the shift, the quotient, the resolvent polynomial, and the scalar inequalities |
| [Permutation](Cloning/Permutation.lean) | The two finite pullback permutations, the normalized partial trace pattern and the three class sums on every one of 64 rows |
| [Private](Cloning/Private.lean) | The 16 rows for trivial private registers, the reduced quotient, the two scalar majorants and the one-sided numerical comparison |
| [Estimates](Cloning/Estimates.lean) | Inner-product inequalities, transfer of projection loss and addition of the trace estimates |
| [Pauli](Cloning/Pauli.lean) | Lemma 4.1 from norm preservation of the four signed sums, self-adjointness and anticommutation of terms on different axes |
| [Resolvent](Cloning/Resolvent.lean) | The finite-dimensional resolvent argument from symmetry, the norm cap and the moment and trace bounds, including the final quadratic form |
| [Joint](Cloning/Joint.lean) | The $9/16$ estimate from the single Bell contractions under commutation, the overlap interval from the angle constraint, and both commutator thresholds, including the bound on the two unit vectors |
| [Blocks](Cloning/Blocks.lean) | The cubic inverse entries and endpoint square, cancellation under an isometry, the finite positive-part test, summation of the local gap and the final estimate $50190\,\varepsilon^2$ |
| [Clifford](Cloning/Clifford.lean) | The parity encoding and all 64 physical rows, the 16 entries of the exceptional component, the largest quartic root and positive eigenvectors for both quotients |
| [Translations](Cloning/Translations.lean) | The quadratic-form estimate from a positive row certificate and the lower threshold on commutation errors |
| [Prices](Cloning/Prices.lean) | The exact witness margins, monotonicity comparison, $1/69$ distance bound from the trace estimates and the scalar transfer to the array score |
| [BellLift](Cloning/BellLift.lean) | Transpose, contraction, squared coefficient and sign identities for the four real Pauli labels and the two endpoints |
| [BranchMass](Cloning/BranchMass.lean) | The two bounds on the relative endpoint and mixed masses in a high eigenspace of the sum of the four tests |
| [Variational](Cloning/Variational.lean) | A scalar limiting sign lemma, the self-contained bound using the input cost, the residual inequality at the printed integers and strict comparisons |
| [Grouped](Cloning/Grouped.lean) | The norm estimate for projected inputs grouped by source, assuming the row norms are bounded by the corresponding source norms |
| [Schmidt](Cloning/Schmidt.lean) | The weighted norm and Gram entry bounds, reshuffling of two factorizations, the two slice tests, the transposed quadratic form, the pairwise ratio inequality and the strict numerical margins |
| [Centered](Cloning/Centered.lean) | Centering, moment entry bounds, reshuffling with distinct weights, weighted positivity, slice estimates and the two new rational margins |
| [Profile](Cloning/Profile.lean) | Rescaling bounds for a two by two eigenvalue problem, the chosen direction, projection estimate for unit vectors and the constants for every prefix |
| [Bounds](Cloning/Bounds.lean) | The residual estimate from an abstract integer expansion, and strict comparisons with Patel’s upper bound |

The matrix game uses complex amplitudes. Some auxiliary estimates are over real inner product spaces, obtained from complex spaces by taking the real part of the inner product.

**Boundary of the formalization.** The origin of the Pauli identities and moment estimates, the rank argument and the perturbation theorem are in the papers. The angle inequality and identification of projected unit vectors in [Fixing one player](../paper/fixed.pdf) are also supplied by the paper. The Lean proof of the vector threshold uses two nonnegative squared norms with rational coefficient $3/16$. The fixed-channel SDP, trace-norm characterization and two-way array reduction have written proofs. The cubic score theorem recomputes the Bell insertions directly on qubit tuples. The other permutation tables have separate operator interpretations in the papers.

The [Python verifier](../certificate/verify.py) checks the group-algebra expansion with exact arithmetic. Lean takes that expansion as a hypothesis and verifies its numerical consequence.

For [block permutations](../paper/blocks.pdf), the construction of the pairings, the local spectral bound and the stationarity calculation are external. The [finite checker](../checks/blocks.py) works over the cubic field. For [Clifford responses](../paper/clifford.pdf), the rank and compression arguments, derivation of the translation matrices and perturbation construction are in the paper. The [table enumeration](../checks/translations.cpp) is separate.

The theorem `Triangle.gameMass` works for actual qubit acceptance projections. If a density matrix is supported on the eigenspace with eigenvalue $k$ and $4(k-1)\ge5197/1000$, write $x$ for the sum of the endpoint acceptance probabilities and $y$ for the sum on mixed questions. It gives $7(x+y)\le16x$ and $x\le y$. In the paper, the adjoint map converts this to bounds on the squared branch norms, and averaging and passage to the limit give $a_0\ge7/32$ and $a_1\ge a_0$. The Lean theorem `Variational.weighted` uses those mass hypotheses and the moment cap to obtain the improved coefficient bound.

For [the variational improvement](../paper/variational.pdf), Lean checks the grouped norm estimate at each finite stage from row contraction and normalization. The limiting inequality, the application of that estimate to the limiting data and the coefficient identity are hypotheses of the numerical implication. The two executable expansions check the identity with exact arithmetic. The theorem `gapReceipt` checks both strict rational bounds on the gap between the two numbers in the receipt.

For [Schmidt spectra](../paper/schmidt.pdf), Lean proves the coordinate inequalities for arbitrary finite index sets and checks the consequences of four residual records. In Sections 7–8 it verifies the scalar comparisons and the real inner product space inequality in the profile argument. The reductions to the arrays, symmetrization, construction of the positive matrices, the finite coefficient expansions, semidefinite duality, and the deduction of the two game theorems from these ingredients remain outside Lean.

For [polynomial matrix bounds](../paper/prices.pdf), the $500$-row Gram matrix is checked by two external programs. The Gram realization, moment hierarchy, commuting limit, operator lift and derivation of the trace norm are written proofs. Lean takes the marginal functionals, their agreement on the prescribed span and the price inequality as hypotheses. It checks the quantitative obstruction and the finite sign tables separately.

The library contains no theorem asserting the exact unrestricted optimum.

## Signed incidence matrices

[Incidence](Cloning/Incidence.lean) checks the two-bit shifts and Walsh cancellation, selection of one table from a distribution with the specified mean and squared-norm control, and the homogeneous cubic test for a strict improvement. [Alphabet](Cloning/Alphabet.lean) proves the neighborhood growth and divisibility lemmas, the local residual estimate, the comparison of powers, the integer trit inequality and the final one-percent comparison. The Gaussian embedding, decoding as a quantum strategy, and the assembly of the estimates including the limit, rounding and spectral arguments are proved in [the paper](../paper/permutations.pdf). The finite tests in [permutations.py](../checks/permutations.py) are separate.

## Single Bell failures

[Localization](Cloning/Localization.lean) gives a finite Gram representation of the kernel in equation (8) of [A linear bound](../paper/failures.pdf), including repeated and zero Schmidt coordinates. It proves the bounds on the kernel, the signed comparison of two blocks, the scalar inequality paying for localization, the spectral comparisons for the cutoff, and the last numerical argument. The theorem `finalBound` assumes the transfer inequality and two analytic estimates. The theorem `quotient` verifies the conversion to the coefficient $7/4$ at the stated normalization. The matrix arguments and their connection to the game, the all-dimension construction and the result on Schmidt lists have written proofs. [The exact tests](../checks/failures.py) cover finite examples.

## Private records

[Records](Cloning/Records.lean) proves the sequential disturbance inequality for a list of self-adjoint positive contractions on a real inner product space. The steps need not commute. It also checks the weighted comparisons from the two transfer equations and the least-squares obstruction for a two-entry row on a private flag. The transfer equations themselves, the derivation of the projections, both theorems and the interpretation for complex states have written proofs in [Private records near equality](../paper/records.pdf). [The tests](../checks/records.py) use finite examples.

## Endpoint rechecks

[Retest](Cloning/Retest.lean) proves the six-factor identity in [Rechecking the endpoints](../paper/retest.pdf) for matrix units with commuting opposite entries in any semiring. The matrices in that lemma are the Bell projections multiplied by the test dimension. It also checks the projection loss, the reflection estimate by completed squares, the inner-product identity for the two orders, the scalar error and zero-miss bounds, and the norm estimate used to recover the standard test. The hypotheses for the scalar comparison include the estimates on the projected difference and the two cross terms. The construction of the Bell data, normalization by the endpoint mass, and the full stability argument are written proofs. The [regression tests](../checks/retest.py) use finite examples.

## Orthogonal records and a neighborhood of measurements

[Neighborhood](Cloning/Neighborhood.lean) proves the skew-block correction, the inner-product expansion with the two indicated remainder bounds, the weak-component estimate, a pivot step and the Bernstein comparison. It also checks the interpolation weights of the second arithmetic proof, the constants in the stability bound and steps from the mixed-column loss to the fixed-player score. The [paper](../paper/neighborhood.pdf) supplies the model reduction, operator estimates, finite matrix construction and rank bound. The two independent integer checks of the five matrices are [direct elimination](../checks/neighborhood.py) and [two auxiliary copies](../checks/neighborhood_cross.py).

## Fixed positions in the four-setting problem

[Matching](Cloning/Matching.lean) proves the scalar-to-vector implication for the two matrices in [Section 3](../paper/matching.pdf). The theorem `Matching.score` takes the row coefficients and two scalar positivity tests as inputs. It works in every finite-dimensional real inner product space for unit lists satisfying the stated row Gram and simultaneous transpose identities. `Matching.fromUpdate` derives scalar positivity from an exact kernel and a positive rank-one update. The file proves the cancellation of the three remaining kernel coordinates from the value and derivative equations. It also checks the harmonic identities, algebra in the position variation estimate, and individual extraction and compression steps.

The two [integer interval](../checks/matching.py) and [rational complement](../checks/matching_cross.py) calculations are external. Lean does not construct the array from gates, prove the three isolating intervals or discharge the finite matrix hypotheses. The full extraction and compression theorems are written proofs.

[OnePosition](Cloning/OnePosition.lean) checks Fourier pooling, the simultaneous transpose and the character on the shifted row, given the indicated hypotheses on the characters and input lists. It also verifies the six residual cancellations and the final comparison assuming the two Gram contributions. The larger certificate in Section 5 uses [a 60-place interval check](../checks/one_position.py) and [a separate test reading the table from the manuscript](../checks/one_position_cross.py). These programs, the construction of the two Gram matrices and the rigidity arguments remain outside the formal proof.

## Residual bounds

[ResidualPrice](Cloning/ResidualPrice.lean) proves the inner product estimate on the two projection ranges, including the qubit comparison when all retained switches go in one direction. It also proves the estimate on the total mass of the two mixed questions for a finite top eigenstate above the threshold, a supporting-vector argument for input costs, the sum comparison for one class and the implication from the five estimates to the earlier rational bound.

[Diagonal](Cloning/Diagonal.lean) checks the one-slot autocorrelation formula, its two-slot use, the passage from scalar to vector quadratic forms, diagonal subtraction, a rounding estimate and a Schur complement step. The theorem `Variational.diagonalBound` gives the new fraction assuming the underlying bound and identity inequality, mass and cost estimates, five residual bounds and the stated lower bound on the ordinary squares. The theorem `Variational.diagonalStrict` proves the decimal comparison and the strict improvement.

[The manuscript](../paper/charges.pdf) supplies the absorption of the Pauli factors into the decoders, the averaging and the limiting argument. The two expansions, the twenty coefficient rows, the five residual sums, the actual diagonal weights and the individual pivot computations are external inputs to the formal implications. The unconditional interval at the top of this page is unchanged.

## Three rows and weighted questions

[Cyclic](Cloning/Cyclic.lean) proves the four-vector dispersion identity, the projection comparison for an operator with given null directions, the Bernstein interpolation rules and the scalar argument for $0<t\le1/5$ from the displayed row estimates. It also checks the endpoint square completion in a real coordinate, the identities for the weights, the uniform cubic, the numerical equality for the strategy, the distance constant and the final readout error estimate.

The [paper](../paper/cyclic.pdf) supplies the block folding, placement of the physical coordinates, polar correction and signed error calculation. The polynomial expansion and the 648 positivity tests use [integer arithmetic](../checks/cyclic.py) and [a second implementation](../checks/cyclic_cross.py) outside Lean. The weighted game theorem is not formalized end to end.

## Endpoint agreement

[Agreement](Cloning/Agreement.lean) proves support Cauchy–Schwarz, the two compression estimates from the abstract support relations, the product inequality, its equality implication, and the mixed quadratic bound for every $s>2$. The linear operator in this file is $2B$ in the [paper](../paper/trines.pdf), and the vector is $(M,N)$ before division by $\sqrt 2$. In the application, the two support actions are left multiplication by $P$ and right multiplication by $Q$. The two commutant projections are $E,F$. The theorem `fromSupports` takes these operator identities, the isometry, the norm bound for $2B$ and the three identifications of its moments as hypotheses. Its proof works in arbitrary finite-dimensional real inner product spaces.

[Trines](Cloning/Trines.lean) checks scalar consequences of (23), the unique third direction, cancellation of contributions of opposite signs, the identity for three rectangular blocks and commutation of projections from an idempotent compression. The channel conversion, the hypotheses of the abstract compression theorem, simultaneous block reduction, pairing, physical reconstruction, referee marginal classification and unequal-weight example are proved in the [manuscript](../paper/trines.pdf). The formal checks do not prove an unrestricted cubic bound.

[CubicMajorant](Cloning/CubicMajorant.lean) proves the three-node quadrature identities and positivity, the explicit rational margin and the obstruction at every allowed threshold through $0.5748311$. It assumes domination only at three numbers. The [exact insertion check](../checks/cubic_majorant.py) computes the moments from physical matrices. The argument that the nodes are spectral values and the comparison with the true inverse are in [Section 8](../paper/trines.pdf#page=17).

## Two labels in the four-projection formulation

[TwoBlocks](Cloning/TwoBlocks.lean) checks identities for matrices in arbitrary finite dimensions. These include the symmetric dilation of rectangular records, products within and across the two groups in the reverse construction, trace identities, the two row sums and the transpose exchange. The choice of sign involutions on the two lists, the full norm reduction and the connection to channels are in [Section 2](../paper/twolabels.pdf#page=5).

[TwoLabels](Cloning/TwoLabels.lean) proves the interpolation from three scalar bounds, the threshold move from 5.192 to 5.191, the weighted gap under the stated norm estimates, the exact cross-term cancellation and two outside-mass comparisons. The hypothesis of `twoTests` supplies the two inequalities after compression. The two-projection argument is on paper. The 283 positive matrices are verified by [exact elimination](../checks/transverse.py) and an [independent check](../checks/transverse_cross.py). This part of the formalization is conditional on those estimates.

## Signed residual correction

[Extended](Cloning/Extended.lean) derives a bound on the mixed mass from the physical projection data and the top eigenspace condition. It checks the lower estimate for the input cost given a supporting vector, the nonnegativity of the new Gram square and the treatment of the unselected terms. It also proves the first and final numerical implications. The last example in [Acceptance](Acceptance.lean) uses the first comparison in the second, with no need for the previous numerical bound.

The analytic passage to a maximizing sequence, the word expansion, the rotation equations, the verification of the particular matrices and the evaluation of their coefficients remain outside Lean. The [integer verifiers](../certificate/extended/README.md) supply the finite data. No claim of a kernel proof of the full numerical upper bound is made.

## Regularity of matrix bounds

[Regularity](Cloning/Regularity.lean) proves scalar facts used to compare the three different thresholds. These include the reciprocal estimate, the discriminants that give strict positivity in dimension three, the cancellation for four probes, the degree estimate given bounds for the interpolation weights, and identities for the comparison on each phase. [Acceptance](Acceptance.lean) applies the threshold theorem to four inequalities and checks the contact at the original lower bound.

The [paper](../paper/regularity.pdf) proves the passage from the game to matrices, the rigidity of the quadratic terms, the interpolation estimate and the operator inequalities. The [arithmetic checks](../checks/regularity.py) are independent of Lean. The obstructions concern a specified dependence of a matrix on its inputs. The unrestricted value remains open.

## Reading a mixed label

[Private](Cloning/PrivateLabel.lean) proves the comparison for two commuting families of projections in a real inner product space. The proof passes from scalar positivity on each pair of labels to a joint inequality for all the vector records. It also proves a coordinate inequality for the two endpoint vectors and the scalar implications for the score and error mass.

The [paper](../paper/private.pdf) explains the reduction, private measurements and the application to the game. The numerical hypotheses on the matrices are checked by [integer determinants](../checks/private.py) and a [second elimination](../checks/private_cross.py). Those computations and the physical example are outside Lean. The [regression test](../checks/test_private.py) compares the tables in the manuscript with the input data.

## Address restrictions

[Address](Cloning/Address.lean) proves the inequality for four labels aligned with one player's address directions. The theorem `four_address_bound` takes a finite array with two address indices, a joint private index, signs with square one, the row and column orthogonality identities and orthogonal compressed rows. It sums a nonnegative eleven-variable form. The file also checks the equality parameters of the scalar form, the quartic price and the use of the largest root. The identification of these arrays and the attaining records with the game is in the [paper](../paper/addresses.pdf).

For the other cases Lean checks the abstract projection sum and cancellation with common coefficients, a distance estimate after adding rank-one terms and the scalar quadratic and cubic interpolation tests. The assembly of the local matrices, their numerical entries and positivity, and the description of all equality patterns are outside Lean. Three integer verifiers are available in [Python](../checks/supports.py), [a second Python implementation](../checks/supports_cross.py) and [JavaScript](../checks/supports_factor.cjs).

## Spectral comparison

[Spectral](Cloning/Spectral.lean) verifies the scalar contact conditions, the two-dimensional reduction given its moments, bounds for the two singular-vector coordinates and the resulting lower bound on a spectral weight. It proves the geometric estimate for arbitrary degree from bounds on the cosine coefficients. It also checks the cost of moving the threshold and the scalar error used for the upper approximation. The consumer combines the interpolation and threshold estimates at degree $m+9$.

The finite-dimensional construction, the singular-value branches, cosine orthogonality, polynomial degree, perturbation argument and the application of the binary record result are in the [paper](../paper/spectral.pdf). The [exact tests](../checks/spectral.py) check the flag calculations and a range of quadrature sizes.

## Two assigned directions

[Directions](Cloning/Directions.lean) proves the projected sum of squares from a common second moment, the four character identities used in the change of basis, and the column averaging identity for an arbitrary real inner product space. The latter proof shifts the column index before summing the cross terms. It also verifies the interpolation weights, the scalar consequence of deleting the contact coordinates, the uniform parameter choice, and the equality value given the norm and overlap data. The consumer uses the four signs in the abstract projection bound and combines the cubic substitution and label mass bound.

The [written proof](../paper/directions.pdf) makes the reduction to these identities, builds the eight forms and classifies equality. The numerical matrices, their kernels and all 498 pivots are checked separately by [exact arithmetic](../checks/directions.py) and [a reconstruction](../checks/directions_cross.py).

## Block-diagonal prices

[Pinching](Cloning/Pinching.lean) proves the norm bound from isometry on a partition, the change of overlap, the two-dimensional quadratic comparison, and scalar bounds on the derivative and correction. It also checks the missing entry interval at the cubic root, the two Schur ratios and the block identities for the explicit matrices. The consumer derives an entry bound given the scalar witness inequalities, applies the angular estimate and checks the second ratio for all admissible coefficients.

[The paper](../paper/pinching.pdf) supplies the semidefinite duality, the geometric reduction, the matrix constructions and the passage to the optimal thresholds. The [rational bisection](../checks/pinching.py) and [independent sign tests](../checks/pinching_cross.py) verify Table 1 separately.

## Shifted Gram squares

[Projection](Cloning/Projection.lean) proves the translation inequality on real inner product spaces, its coefficient expansion, the one-sided eigenvector identity, two limit tests under uniform Taylor estimates, the quadratic coefficient formula and the five-class scalar comparison. It checks the exact numerical margins in both tables. The consumer instantiates the final bound with the derivative data and checks the finite-rotation margin.

The [manuscript](../paper/projection.pdf) supplies the reduction from channels, the averaging subsequence, the physical variation paths and uniform remainder estimates, the interpretation of the Pauli words, and the use of the signed expansion. The [integer programs](../certificate/expanded) check the large factors, their positivity comparisons, and the rotation calculations. The Lean theorem `Cloning.Projection.fromIdentity` takes the resulting inequality and bounds on the moments and costs as hypotheses.

## Product inputs for the four-setting test

[Product](Cloning/Product.lean) proves existence and uniqueness of the isolated root, the score bracket, both contact equations and the final step for the omitted coefficients. It proves the scalar cutoff, estimates used to remove the negative labels, a weighted-average inequality and the lower bound on the off-diagonal terms given the norm estimate. It checks the rational upper comparison for compatible occupied pairs and the strict gain in the two-dimensional example given its expression. Four further lemmas cover the algebraic substitution and estimates for the correction to the forms.

The [paper](../paper/product.pdf) supplies the reduction to scalar arrays, the full equality characterization, the simultaneous diagonalization argument, the norm estimates and the construction of both examples. The [interval calculation](../checks/array_rank.py), [second calculation](../checks/array_rank_cross.py) and [exact algebraic verification](../checks/array_rank_exact.py) check the positive forms outside Lean.

## Rank two with vanishing incompatible pairs

[JointInputs](Cloning/JointInputs.lean) checks the angle parametrization, the polynomial comparison in the estimate for a single direction, the pointwise and summed scalar inequalities used for the diagonal matrix estimate, the four-line rectangle weights, the final bound from the two costs and the rank-two example's constants. The geometry of the occupied spaces, the choice of eigenbases, the reductions to scalar inequalities and the isometry constructions are in the [paper](../paper/product.pdf).

## Finite shifts and nonattainment

[Shifts](Cloning/Shifts.lean) proves the error and root comparisons, the sine recurrence and its summation implication, the loss estimate for replacing two maps by equal maps and the numerical implications for both witnesses. The linear algebra lemmas give the finite-rank contradiction under the complementary equations, perpendicularity and injectivity assumptions. Further lemmas check the final algebraic contradiction for the space of small norms, the scalar propagation and the quantitative conclusion from the spectral deficit estimate.

The [manuscript](../paper/shifts.pdf) supplies the reduction to a row contraction, the construction on trees, the geometry and polar variation giving the complementary equations, and the analytic estimates on sequences of matrices. The [integer witnesses](../checks/shifts.py), [separate construction](../checks/shifts_cross.py), [direct Bell contractions](../checks/shifts_game.py), [algebra checks](../checks/shifts_lemmas.py) and [finite-tree bracket](../checks/shifts_tree.cpp) run outside Lean. These results concern the restricted four-setting comparison.

## Computational readouts with no private register

[Qubit](Cloning/Qubit.lean) checks the elimination of the two scalar equations for matching parity readouts, monotonicity of the polynomial of degree eight and a strict root bracket. The formalized estimates include the quartic factorization, bounds on its coefficients, three square inequalities and their combination into the local bound under the stated scalar hypotheses. It also checks the arithmetic converting the two certified savings to score bounds.

The [paper](../paper/qubit.pdf) gives the reduction from the game, the finite partition and the derivation of these scalar hypotheses from complex vectors. The [main verifier](../checks/qubit.py), [independent interval check](../checks/qubit_cross.py), [witness](../checks/qubit_witness.py) and [complex insertion tests](../checks/qubit_orientation.py) run separately. This result assumes that each player's four original tested computational bits commute.

## Bit flips and near-optimal states

[Angles](Cloning/Angles.lean) proves that the cubic root lies in the interval used in the two price verifiers. It proves positivity of all 1,934 primitive signed triples in the list by integer reduction in the kernel and an interval comparison. The 10,883 queries include 158 zeros. The [list comparison](../checks/angles_lean.py) extracts the primitive rows used by the [angle](../checks/angles.py) and [designated player](../checks/angles_designated.py) checks. Equality of coefficients with the original expressions, including the reduction to zero, is checked externally.

The module also checks the two label permutations, pairwise separation of the tags, selected scalar implications in the stability argument, the mass identity and the interval for the correlation radius. The [paper](../paper/angles.pdf) supplies the operator proof, the passage to the tables, the constructions and the quantitative classification. A [second calculation](../checks/angles_cross.py) and [tests of the Bell projections](../checks/angles_game.py) run separately. Both classes assume commutation of the original tested computational readouts.

## A missing power sum and separate trace bounds

[MomentData](Cloning/MomentData.lean) checks the seven integer inputs in the [appendix](../paper/moments.pdf#page=9). The kernel verifies the scaled column identities, the leading minor inequalities for the contractions, positive mixture weights, cancellation of all six trace differences and a strict rational score comparison. [MomentScore](Cloning/MomentScore.lean) proves the implication for the real root of the cubic. [Moments](Cloning/Moments.lean) builds finite lists of positive integer scales and integer counts. It proves cancellation through any prescribed finite degree except the chosen order and bounds the fraction of mass coming from interchanged copies.

The [source comparison](../checks/moments_source.py) matches the paper and [JSON](../checks/moments.json) to the typed inputs. The [independent rational verifier](../checks/moments_cross.py) enumerates all 625 ordered fourth-degree words. The group reduction, the matrix interpretation, the application to physical arrays and the proof of the sharp size bound for multisets are written arguments. The Lean construction with integer scales proves the existence of finite counts without the polynomial size estimate.

## Pauli words and the signed estimate

[BellWords](Cloning/BellWords.lean) proves a two-sided inverse identity assuming the two projection and contraction identities. It checks the lower comparison at $0.57631533$, the excess above $1/240$ at $0.575$ and the upper implication at $0.57631548$ from the given scalar totals and residual estimates. The [Python](../checks/bell3.py) and [Node.js](../checks/bell3_cross.mjs) programs check the integer table and dual. The Gram construction, dimension count, duality argument and convergence to the commuting value are in the [paper](../paper/bellwords.pdf).

[ReturnSlope](Cloning/ReturnSlope.lean) proves the $17/15$ estimate, the bound $11/250$ on the slope after scaling, and the rational upper comparisons for the two coefficient lists in [Projection](Cloning/Projection.lean). The variable multiplying the difference from the trial in Lean is $-10^{60}$ times the paper's $v$. Applying the result to a game assumes the mass, moment, variation and signed identity estimates in the statement. The [calculation](../checks/signed_trial.py) verifies the grouped weights against the input and the two totals against the transcripts when supplied. The physical argument, the transfer to commuting players and the integer expansions are outside Lean.

## Rounding and growth

[Growth](Cloning/Growth.lean) proves the scalar estimates in [Rounding finite word data](../paper/rounding.pdf). These include the endpoint mass floor, the rational upper comparison from the given coefficient totals, a choice between two variations under the error inequality, their numerical gains and a finite iteration assuming the stated one-step estimates. The projection construction, norm estimates, expansion, rotation equations and derivation of the hypotheses for this game remain outside Lean. The [input checks](../checks/commutators.py) use exact integers and rationals.

## Distinct Schmidt coefficients

[Levels](Cloning/Levels.lean) covers scalar parts of the [paper](../paper/levels.pdf). These include the logarithmic and variance comparisons, the effect of normalizing an ensemble, the loss implied by the path and singular value estimates, the grid threshold change, and the comparison from the 90 residual coefficients. The sign of the two-level quadratic on $[315,340]$ and the bound on the logarithmic mesh are proved in Lean. The constructions of the ensemble and the examples, the reduction from the original game, and the identification and positivity of the large matrices remain outside Lean. The [two integer programs](../checks/levels) check those matrices. The proof of the scalar threshold change alone gives no algorithm for computing $p_k$.

## Varying the accepted inputs

[Increments](Cloning/Increments.lean) verifies the change in the quadratic form for arbitrary finite families in a real inner product space. It retains the short square in the translated comparison. The theorem `assembled` combines the variation inequalities with two signed expansions, mass, overlap and slope hypotheses to obtain the [rational endpoint](../checks/interval-increments.json). The module checks the decimal bounds and improvement, including which way to divide by the uncertain slope. `range` treats scores below the mass estimate separately.

The use of actual players, the limiting argument, and the proof that the integer expansions have the stated coefficients remain outside this module. The [two additional checkers](../certificate/increments/README.md) use the earlier table and verify the 642 coefficients. This leaves the unconditional Lean interval for finite channels at the top of this file unchanged.

## Invariant supports and weights

[SupportWeights.lean](Cloning/SupportWeights.lean) treats the [weighted comparison](../paper/supportweights.pdf). `projection` proves the estimate for two self-adjoint idempotents with the two specified triple products. `array` and `transposeCost` give the resulting cross estimate assuming the two norms and the mixed inner product. `blocks` checks the four-coordinate quadratic inequalities from scalar data, with the other mixed block obtained by exchanging the inputs. `certified` combines the summed cell comparison, a readout Cauchy inequality and the array bound.

`lowValid` and `highValid` verify the coefficients, matrix tests and plane equalities in the two branches. The variables are $y=s-2$ in the first and $w=z-1$ in the second. `envelope` joins the branches at zero disagreement weight and selects the smaller rational function for every $s>2$. `cycle` checks the two-label value identity. `crossover` and `uniform` check the threshold relations. The construction from actual records, the trace identities furnishing the hypotheses, and the reduction between channels and the four projections are external to this module. The uniform upper bound still needs the support hypothesis in this proof.

## Ordered measurements

[Readouts.lean](Cloning/Readouts.lean) proves the matrix step in [Section 3](../paper/readouts.pdf#page=5) in a real inner product space. A complex space can be treated using the real part of its inner product. `lift` passes from positive scalar forms to vector Gram forms. `ordered` sums over the second measurement and keeps only the diagonal blocks of the fixed matrix. It assumes no commutation between the two measurements. `freeSum` handles a constant block, and `interval` checks the implication from Bernstein coefficients. `allBound` and `shortGap` give the numerical implications under the stated cost comparison.

The [generator](../checks/readouts_lean.py) records the nonzero signs from the exact computation for the two designations. Of 1,038 sign queries, 77 return zero. Normalizing the rest gives 440 distinct positive triples. Lean proves positivity for each at the cubic root. Generation of the triples, the matrix tests, the cancellations for physical insertions and the deduction for the full strategy are outside this module. The [exact verifier](../checks/readouts.py) and [Bell contractions](../checks/readouts_game.py) check the finite arithmetic and the example.

## Parity agreement

[Parity.lean](Cloning/Parity.lean) adds 24 theorems for the [parity paper](../paper/parity.pdf). The geometry lemmas show how the symmetrized product of the two bit reflections commutes with them, contracts norm and compresses on an eigenspace. The next lemmas treat an orthogonal split and the scalar choice of sign. The final group combines interference estimates, proves the numerical coefficient in the score bound and checks the conversion from the assumed costs to the score and parity error bounds.

The choice of physical projections, the simultaneous spectral decomposition, the full row and address identities, and the passage from channels to the hypotheses remain paper proofs. The [exact checker](../checks/parity.py) verifies the finite costs and the construction. The [complex examples](../checks/parity_numeric.py) exercise the two choices of splitting player.
