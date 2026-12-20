# Lean 4 coverage for the odd trial functions

[Paper](../paper/odd.pdf) · [Exact certificate checks](../checks/odd/README.md) · [Acceptance file](OddAcceptance.lean) · [Axiom report](odd-axioms.txt)

From this directory, with the pinned Lean 4.19 toolchain and Mathlib dependencies available, run

```sh
lake build CQC.RotationGram CQC.OddTrial CQC.OddScalar
lake env lean -DwarningAsError=true OddAcceptance.lean > odd-check.txt
cmp odd-axioms.txt odd-check.txt
```

The acceptance file exercises a zero factor in the mixed power inequality, the endpoints of the order weights, the large-mean cost and two tight scalar bounds. It requests the axioms of 27 new theorems and two previously proved Gram implications. The report contains only subsets of the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or additional axioms.

## Formal statements

* [CQC.OddTrial](CQC/OddTrial.lean) treats scalar support, loss bounds and cancellation in the two variational tests. It checks the rotated coefficients in the middle band, preservation of the sum of the two quadratic costs, the comparison of weights and the resulting bound in bits. In particular, `trial_bound` takes the variational estimates as hypotheses.
* [CQC.OddScalar](CQC/OddScalar.lean) includes the mixed power inequality for every pair of exponents, the polynomial minorant calculation, the reciprocal tangent, the error allowance and the implication for the small square. It also gives the reciprocal completion of a square, the large-mean remainder, cost comparison and conversion to bits.
* [CQC.RotationGram](CQC/RotationGram.lean) supplies the earlier implications `gram_sign` and `certificate_sign` for the signs of complex forms under explicit hypotheses.

## Scope

The formalization does not construct the entropy losses, prove the integral inequalities or establish the operator estimates from density matrices. The Python and C++ programs check the particular integer identities and interval bounds separately. The singular limits and the assembly of the three theorems are mathematical arguments in the paper. Neither the full paper nor the unrestricted inequality has been formalized end to end.
