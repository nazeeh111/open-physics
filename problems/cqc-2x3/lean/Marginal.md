# Lean 4 coverage for the qutrit marginal tests

[Paper](../paper/marginal.pdf) · [Exact checks](../checks/marginal/README.md) · [Acceptance file](MarginalAcceptance.lean) · [Axiom report](marginal-axioms.txt)

From this directory, using the pinned Lean 4.19.0 and mathlib toolchain, run

~~~sh
lake build CQC.MarginalMatrix CQC.Marginal CQC.MarginalTable
lake env lean -DwarningAsError=true MarginalAcceptance.lean
~~~

The three modules have 26 audited theorem declarations. The report uses only standard Lean dependencies among `propext`, `Classical.choice` and `Quot.sound`. These proofs have no admissions or new axioms.

- [MarginalMatrix.lean](CQC/MarginalMatrix.lean) constructs the skew correction for a Hermitian matrix with zero diagonal in the measured basis. The theorem `cancel` proves the matrix identity used before equation (23). The real cubic, marker, orthogonality and weighted norm identities justify the reductions in (21), (22) and (26).
- [Marginal.lean](CQC/Marginal.lean) proves a polynomial form of the contradiction from the two residual inequalities at the common tangent, checks both sets of coefficients in (29), and proves scalar estimates for the absolute moment, endpoint comparison, imaginary coordinate and final contradiction.
- [MarginalTable.lean](CQC/MarginalTable.lean) treats any finite weighted tables. The theorem `common` derives $\max(p,q)>m$ from the normalized hypotheses. The proof expands the perspective square, sums over the actual weights, optimizes a quadratic and applies the paired estimate. Inputs include (30), the third moment bounds, common tangent coefficients and the cross-variance bounds.

This is a partial formalization. The quantum entropy losses, derivation of the scalar support from the qubit entropy, the third moment extremization, the full operator inequalities giving the ratio bounds, the subsequent profile argument above $m$, the spectral estimates, limits and equality classification remain in the paper. The unrestricted qubit–qutrit inequality remains open.
