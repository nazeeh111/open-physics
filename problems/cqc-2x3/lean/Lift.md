# Purification estimates in Lean 4

[Paper](../paper/lift.pdf) · [Rational calculations](../checks/lift/README.md) · [Acceptance file](LiftAcceptance.lean) · [Axiom report](lift-axioms.txt)

## Reproduction

Use the versions of Lean and mathlib pinned in this directory, both 4.19.0.

~~~sh
lake build CQC.LiftBounds CQC.LiftSeries CQC.LiftRate
lake env lean -DwarningAsError=true LiftAcceptance.lean > lift-check.txt
diff -u lift-axioms.txt lift-check.txt
~~~

The four modules provide 32 named theorems and four definitions. The acceptance file tests eight cases, including zero entropy contributions, tied spectra, and the two interval endpoints. It reports the dependencies of all 36 declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur. No admissions or added axioms are used.

| File | Formal content |
|---|---|
| [LiftEnds](CQC/LiftEnds.lean) | Positive polynomial decompositions on $[0,1]$, the two orientation endpoint implications from the analytic bounds on $H$ and $\beta$, and the factorization at the radius. |
| [LiftSeries](CQC/LiftSeries.lean) | A real power series with a single coefficient sign change after the constant term is positive if both endpoints are positive. The hypotheses specify sums at the two arguments and a sign order. |
| [LiftBounds](CQC/LiftBounds.lean) | The normalized coefficient identity for the terms common to all positive indices, the square identity of Lemma 3.1, the weighted determinant and quadratic test, residual and projection estimates, and the entropy bookkeeping from the branch inequalities. |
| [LiftRate](CQC/LiftRate.lean) | Scalar entropy estimates with a zero-weight branch, the order and mass of the matching spectrum, and the logarithmic comparison that retains $d-e$ in the leading term. |

## Boundaries of the formalization

The statement `one_turn_interval` proves positivity from positive endpoints. The assignment of the analytic coefficients, their monotonicity, convergence, the extra term for index one and the series bounds are manuscript arguments. The proofs about quantum states, Schmidt projections, information, the selection of a reference and construction of the matching state are also in the paper. For example, `projection_cost` takes scalar estimates obtained by Hilbert–Schmidt Cauchy–Schwarz, and `matching_bound` takes the estimate on the part of the entropy involving $1-q$ and $1-d$. The table cutoffs and examples are checked independently in Python. The combined quantum theorems are not formalized end to end.
