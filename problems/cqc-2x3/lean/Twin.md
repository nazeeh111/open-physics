# Complementary correlations on every qutrit plane

[Paper](../paper/twin.pdf) · [Exact checks](../checks/twin/README.md) · [Acceptance file](TwinAcceptance.lean) · [Axiom report](twin-axioms.txt)

## Reproduction

Use the pinned Lean and mathlib 4.19.0 project from this directory.

~~~sh
lake build CQC.TwinBlocks CQC.TwinDual CQC.TwinEliminate CQC.TwinHessian CQC.TwinInterval CQC.TwinPlane CQC.TwinTransfer
lake env lean -DwarningAsError=true TwinAcceptance.lean > twin-check.txt
diff -u twin-axioms.txt twin-check.txt
~~~

The eleven modules contain 88 named theorems. The acceptance file checks 125 named declarations and five boundary examples, including a point interval, a singular matrix, coincident spectral nodes and a vanishing block probability. The axiom report uses only standard Lean axioms. The modules introduce no axioms or admissions.

## Scope of the formal argument

| Module | Verified statements |
|---|---|
| [TwinPencil](CQC/TwinPencil.lean) | Bernstein and concavity alternatives, the exact determinant and a sum of squares for the matrix in (27). The endpoint tests imply nonnegativity throughout the interval, including intervals of length zero. |
| [TwinSpatial](CQC/TwinSpatial.lean) | The spatial matrix evaluation, the chord in the reciprocal parameter, the leakage cap and monotonicity in the two divided differences. `Spatial.Cell.bound` uses the two endpoint test records. |
| [TwinScores](CQC/TwinScores.lean) and [TwinEliminate](CQC/TwinEliminate.lean) | Normalization of (24), elimination of the three scalar scores and the lower bound (26), given the positivity and inverse hypotheses in (25). |
| [TwinDual](CQC/TwinDual.lean) | The scalar comparison from the uniform-plane frame estimate and the leakage terms used to eliminate the scores. |
| [TwinInterval](CQC/TwinInterval.lean) | Propagation of real affine errors in sums, products and quotients, including coefficient rounding and a positive-part square at a sign change. |
| [TwinHessian](CQC/TwinHessian.lean) | Determinant reduction, substitution on the square, factorization for coefficient one, monotonicity in the series lower bound, the segment comparison and a far-case inequality. |
| [TwinPlane](CQC/TwinPlane.lean) | Scalar identities for the two directions of (12), their weights, the divided-difference formula, normalization and the parameter ranges. |
| [TwinLoss](CQC/TwinLoss.lean) | Combining losses, the variance completion with the discarded nonnegative term, interpolation in the squared mean and reciprocal weight, the flag identity and bounds on the endpoint coefficients. |
| [TwinTransfer](CQC/TwinTransfer.lean) | The bounds on the three costs, the implication from the estimated terms to (30) and (42), and the zero case. The hypotheses of `lift_transfer` isolate the estimates proved in the manuscript. |
| [TwinBlocks](CQC/TwinBlocks.lean) | The weighted square inequality for two blocks, the absolute-moment test under the entropy and concavity hypotheses, and preservation of the test under radial scaling. |

Theorem 1.1 is a mathematical proof with finite checks. The Lean development covers parts of that proof. The operator integral identities, passage from physical states to the trial forms, actual frame theorem, concavity inputs, complete analytic estimates, singular limits and exact examples are outside this formalization. The Hessian grids and nine closed covers are verified by the bundled programs. Lean does not execute the programs, verify the implementation of fixed-width integers or supply proofs of all the inputs of `Spatial.Cell.bound` and `lift_transfer`.
