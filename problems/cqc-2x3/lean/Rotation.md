# Lean 4 coverage of the fourth-power trace bound

[Paper](../paper/rotation.pdf) · [Integer certificates](../checks/rotation/README.md) · [Acceptance tests](RotationAcceptance.lean) · [Axiom report](rotation-axioms.txt)

From this directory use the pinned Lean 4.19.0 and mathlib versions.

```sh
lake build CQC.RotationSchur CQC.RotationWeight CQC.RotationGram CQC.RotationBound CQC.RotationSharp CQC.RotationBand
lake env lean -DwarningAsError=true RotationAcceptance.lean
```

## Formal statements

All these statements are in `CQC.Rotation`.

- [RotationSchur](CQC/RotationSchur.lean) works with four real coordinates for a complex column. It proves the test by principal minors, including a zero diagonal, the shear, the skew reserve, the completed square identity and the Schur inequality. The theorem `rotation_budget` accounts for the constant shift in (16) given the two norm relations.
- [RotationWeight](CQC/RotationWeight.lean) proves the hyperbolic inequalities in Lemma 3.1, including the difference quotient argument for (11), equal frequencies and the values at zero. Theorems `tilted_lower` and `entry_bound` apply to the explicit transform formulas. The interpolation parameter is $4\delta/(3+\delta)$.
- [RotationGram](CQC/RotationGram.lean) proves the finite sum identity for a Gram factor, the residual estimate from row sums and the implication from the weighted polynomial identity with zero centering term to nonnegativity. The dimensions can vary between blocks. The quadratic forms for complex columns are split into their real and imaginary parts.
- [RotationBound](CQC/RotationBound.lean) proves the trigonometric and scalar error estimates in Lemma 5.1 and the deduction of the matrix bound from the three entry estimates. It also supplies convex averaging and a weaker variance conversion.
- [RotationSharp](CQC/RotationSharp.lean) proves the stronger coefficient on the two squares from the stated angular and norm inputs. The theorem `joint_angular_cost` proves the constant $99/10$ by splitting at $1/5$. Theorems `variance_sum_x` and `variance_z` give the two scalar estimates. Theorems `sharp_corner` and `sharp_gap_bits` pass from the reserve to the factor $1/(100000\ln 2)$ in bits.
- [RotationBand](CQC/RotationBand.lean) proves the coordinate bounds, coverage of the mesh by all 18 closed intervals and the maximum interval length. The theorem `combine_comparisons` transfers the lower bound through the weighted pair of polynomial comparisons. Theorems `band_corner` and `band_gap_bits` give the factor $1/(500000\ln 2)$ under the stated scalar hypotheses.

The acceptance file includes a singular form, an imaginary entry, an endpoint of a localizing interval, a zero frequency, repeated frequencies, the two angular regimes, opposite corners, a zero-variance case, a point between the two squares and the boundary of the band. It asks for the axiom dependencies of all 62 public theorems across the six modules. These use only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` or subsets of them.

## Outside Lean

The density operator and entropy arguments, the multivariate trace inequality, the kernel calculation, evaluation of the Fourier integral, its quadrature bounds and the singular limit are in the paper. The specific finite identities, block factorizations and angular enclosures are separately checked by the integer programs. Lean proves implications from their mathematical premises. The complete band theorem and the unrestricted conjecture have no end-to-end formal proof here.
