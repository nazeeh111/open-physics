# Lean 4 coverage for one nearly uniform readout

[Paper](../paper/balance.pdf) · [Exact checks](../checks/balance/README.md) · [Acceptance file](UniformAcceptance.lean) · [Dependencies](balance-axioms.txt)

Use the repository's pinned Lean 4.19.0 and mathlib from this directory.

~~~sh
lake build CQC.UniformCuts CQC.UniformTables CQC.UniformMatrix
lake env lean -DwarningAsError=true UniformAcceptance.lean
~~~

[UniformCuts.lean](CQC/UniformCuts.lean) proves the real coefficient inequalities for the geometric mean error, the imaginary coordinate and the moment bound. It also handles the scalar contradiction for the two laws and both perturbation thresholds.

[UniformTables.lean](CQC/UniformTables.lean) proves finite weighted Cauchy estimates, the supporting inequality and its sum, the fourth moment estimate using only occupied probabilities, and the comparison `separation` for two finite tables. Here $m=\sqrt\mu$, $g=p/k_Z$, and the centered coordinates in each table are $X=(u-x)/a$ and $Z=(v-z)/b$. The normalized residual is $X+rZ+grXZ$. The proof allows zero weights. The variance data, the bound on the squared residual and a cubic estimate on the second table are explicit hypotheses. The lemmas `local_plane` and `tangent` treat the preceding reduction separately.

[UniformMatrix.lean](CQC/UniformMatrix.lean) proves the associator identity, cancellation of the cyclic sum, preservation of the third diagonal entry, positive semidefiniteness of both complex three-by-three perturbations by factorization, the three-vertex path inequality and the addition of two variational bounds.

[UniformAcceptance.lean](UniformAcceptance.lean) uses the main declarations at the required types and queries the axioms of all 28 named theorems. The audited dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.

This is partial formal coverage. The derivation of the entropy and metric estimates, concavity on the disk, the connection from a density operator to the table hypotheses, the earlier matrix certificates, the full perturbation argument and the equality and singular limits remain mathematical proofs in the paper and its cited sources. The universal conjecture is open.
