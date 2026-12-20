# Lean 4 coverage for separated qutrit eigenvalues

[Paper](../paper/separation.pdf) · [Independent arithmetic](../checks/separation/README.md) · [Acceptance file](SeparatedAcceptance.lean) · [Axiom report](separation-axioms.txt)

From this directory, with the pinned Lean 4.19.0 and mathlib dependencies, run

```sh
lake build CQC.SeparatedGram CQC.SeparatedLoss
lake env lean -DwarningAsError=true SeparatedAcceptance.lean
```

## The matrix statement

[SeparatedGram.lean](CQC/SeparatedGram.lean) proves `CQC.Separated.comparison`, the quadratic form inequality (20) in one of its two orders. Take two real unit vectors $p,q$ with $c=p\cdot q\ge 0$, and set $a=p_3$, $b=q_3$. The angle input is

```math
w^2\left(\frac{(a+b)^2}{2}-(a-b)^2\right)
\le (1-3c)(1-w^2)+\frac{2(1+w)(e+f)}{1-93/500}.
```

For $2/5\le w\le1$ and $0\le e,f\le93/500$, the theorem selects an order that works for **every** real test vector. The definition `weight e p r` is $r^{\mathsf T}U_e r$. The proof uses a two-variable quadratic form and completes three squares to lift its sign to dimension three. The argument does not divide by the sine of the angle and includes parallel and orthogonal unit vectors. The variable `t` in the polynomial modules denotes $c$, distinct from the second eigenvalue in the paper.

## How the polynomial is checked

- [Packing](CQC/SeparatedPacking.lean), [Terms](CQC/SeparatedTerms.lean), [Digits](CQC/SeparatedDigits.lean) and [Transfer](CQC/SeparatedTransfer.lean) prove the integer sign test. The four mixed-radix digits index 2,736 coefficients. Each coefficient has a 512-bit field in each of two nonnegative integers. Bounds on the numbers of signed terms prevent carries and borrows in the offset comparison. `CQC.Packing.sign_of_pass` turns the bit comparison into nonnegativity for all nonnegative homogeneous coordinates.
- [Boxes](CQC/SeparatedBoxes.lean) checks all 14 integer expressions by `decide +kernel`. [Polynomial](CQC/SeparatedPolynomial.lean) and [Evaluation](CQC/SeparatedEvaluation.lean) prove the normalizations, evaluate the formulas at the real parameters and establish `on_box` at both endpoints and throughout each interval. [Intervals](CQC/SeparatedIntervals.lean) joins the boxes. The non-strict sign suffices here. The [Python calculation](../checks/separation/boxes.py) separately checks strict positivity of each coefficient by expanding in powers and transforming along each coordinate.
- [Order](CQC/SeparatedOrder.lean) and [Determinant](CQC/SeparatedDeterminant.lean) handle the two weights, the choice of the lower or upper endpoint and the return to the two original determinant numerators. Theorem `two_orders` gives that at least one numerator is nonnegative.
- [Loss](CQC/SeparatedLoss.lean) proves numerical implications used in the spectral and rare-outcome cases, the conversion from the two measured loss inequalities to the bound in nats, and the trace threshold from the two-dimensional determinant inequalities.

The acceptance file checks the comparison with the stated constants and quantifiers, the sign transfer, a missing outcome and the final loss implication. It also tests that widening a box to $w=19/50$ fails the same certificate. It queries the axioms of all 67 public theorems in these modules. The dependencies lie in `propext`, `Classical.choice` and `Quot.sound`.

The formalization starts from real parameters and explicit hypotheses. Constructing the operators from a state, the measurement and entropy estimates, the angular input from the compressed measurements, the equality argument and the singular-state limits remain proofs in the paper and its references. The example spectra and entropy intervals have separate rational checks. The unrestricted conjecture remains open.
