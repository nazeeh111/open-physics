# Lean coverage near two fair qubit readouts

[Paper](../paper/central.pdf) · [Exact checks](../checks/central/README.md) · [Problem and status](../README.md)

From this directory, with the pinned Lean 4.19.0 and mathlib release, run

~~~sh
lake build CQC.CentralMatrix CQC.Central
lake env lean -DwarningAsError=true CentralAcceptance.lean
~~~

[CentralAcceptance.lean](CentralAcceptance.lean) prints the dependencies of [29 public theorems](central-axioms.txt). Only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` occur. The modules use no admissions or additional axioms.

## Scope

[CentralMatrix.lean](CQC/CentralMatrix.lean) proves Lemma 6.1 for arbitrary finite square complex matrices with Hermitian $U,J,T$. Its theorem `CQC.CentralMatrix.jordan` takes upper bounds on the squared operator norms in the form of inequalities on every complex column vector. It proves the Hilbert–Schmidt estimates, the trace relation under cyclic permutation and reversal, and the sum of squares used to estimate the Jordan product. It allows singular $T$ and requires no trace normalization.

[Central.lean](CQC/Central.lean) proves the product tangent estimate, several steps for the reciprocal and its supporting plane, the sixth-degree inequality, the coefficient extraction on quadratic polynomials, and the final scalar bounds. The last deduction takes the paired information estimate and the certified polynomial inequality as hypotheses. It converts the resulting lower bound to bits.

The passage from a density operator to the two entropy losses, the integral representation, the series and probability arguments, the rational qutrit certificate and the limiting step at zero eigenvalues are outside these two modules. They are treated in the article and exact checks. The unrestricted qubit–qutrit sign remains open.
