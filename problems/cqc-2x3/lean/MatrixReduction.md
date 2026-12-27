# From the two quadratic inequalities to small matrices

[Cover](Cover.md) · [Acceptance statements](MatrixAcceptance.lean) · [Axiom report](matrix-axioms.txt)

The theorem [two_tests](CQC/MatrixEntry.lean) reduces the tile part of the proof to two continuous assertions once the itinerary, moment inequalities, cost inequalities and scalar checks hold. The first assertion, `Across L Entry.Matrices`, concerns two real symmetric matrices per rectangle and point. The second, `Across L Entry.Supports`, concerns the disk support inequality. Both are hypotheses. A successful reduction alone certifies neither assertion on the archive.

## Exact borders

Use the feature vector in [the trial construction](CQC/AssemblePlan.lean). Write $A=\operatorname{sym}(E-N)$ and $B=\operatorname{sym}(E-N+F+D)$. Symmetrization preserves the real quadratic form. For a vector $v$, a scalar $s$ and a list $y$ of auxiliary coordinates, the two polynomials are
$$
 v^T A v+2s\,k^T v+p s^2,
 \qquad
 v^T B v+2s\,k^T v+p s^2+
 \sum_j(2y_j m_j^T v+h_j y_j^2).
$$
Here $p$ denotes the scalar pivot. [BorderCertificate](CQC/BorderCertificate.lean) identifies the matrices with these polynomials by finite sums. The validity criterion also requires $p>0$ and $h_j>0$. When $k=0$, the term $p s^2$ is independent and can be dropped. No inverse of the feature matrix is taken, so singular positive semidefinite matrices are allowed in the reduction.

## Retained coordinates

Indices start at zero. A list before the vertical bar consists of feature coordinates. The symbols to its right denote additional scalar coordinates in order. The dimensions include these extra coordinates.

| Trial | First test | Dimension | Second test | Dimension |
|---|---|---:|---|---:|
| B, bounded | 0 1 2 3 4 | 5 | 0 1 2 3 4 5 6 ∣ y₀ y₁ | 9 |
| U, unrestricted | 0 1 3 4 ∣ s | 5 | 0 1 3 4 6 ∣ s y₀ y₁ | 8 |
| T, tail | 0 1 3 4 | 4 | 0 1 3 4 6 ∣ y₀ | 6 |

[BorderIndices](CQC/BorderIndices.lean) defines the maps explicitly. The first U matrix is conjugated by $\operatorname{diag}(1,x,1,1,1)$. The tile predicate requires $x>0$. The fair-readout boundary $x=0$ is handled outside this test. [BorderCompression](CQC/BorderCompression.lean) proves sufficiency by transporting a vector to the retained coordinates and dividing by the nonzero diagonal entries. Symmetry gives zero columns from zero rows.

## Why the deletions are exact

The catalog masks are checked on the actual coefficient data. In U, the forward trial row in columns 2 and 5 is exactly $D_{1,2}$ and $D_{1,5}$, respectively. Subtraction of the upper row therefore gives zero in both positions. The reverse row vanishes there as well. [MatrixMatch](CQC/MatrixMatch.lean) proves these identities before any interval enclosure. For T the required entries of $D$ vanish by [MatrixWeights](CQC/MatrixWeights.lean). Each contributing atom has both coefficients zero or its relevant weight is zero at all four corners. Bilinear interpolation preserves that zero. The U pivot and its complement are strictly positive by interpolation of strict corner inequalities.

[MatrixEntry](CQC/MatrixEntry.lean) combines these facts with the earlier tests on each allowed point of a rectangle. It makes no assertion that all box coordinates outside the allowed domain correspond to states. The final result of this stage is conditional even when all scalar checks have been discharged.

## Replay

From the Lean project with the pinned dependencies installed, run

```sh
lake build CQC.MatrixEntry
lake env lean -DwarningAsError=true MatrixAcceptance.lean > matrix-report.txt
diff -u matrix-axioms.txt matrix-report.txt
```
