# Complex squares and information loss in two qutrit bases

[Article](../paper/square.pdf) · [Checked rational data](../checks/square/README.md) · [Boundary cases and audit](SquareAcceptance.lean) · [Axiom report](square-axioms.txt)

Use Lean 4 and mathlib v4.19.0 from this directory.

~~~sh
lake build CQC.RayLink CQC.RaySharp
lake env lean -DwarningAsError=true SquareAcceptance.lean > square-check.txt
diff -u square-axioms.txt square-check.txt
~~~

The five examples check zero columns, a singular Gram matrix, a zero candidate for the joint column approximation and the attaining pairs for ratios $1$ and $2/5$. The file also prints the axiom dependencies of 114 named declarations. The proofs use only standard Lean axioms.

## Scope

For the first measurement take weight $1$ and for the second weight $\beta$. All sizes in the grid calculation are explicit. The two coordinates of a form refer to two Hermitian amplitudes. Its cost is its smaller eigenvalue.

| Module in CQC | Verified step |
| --- | --- |
| [RayCost](CQC/RayCost.lean) | The least eigenvalue formula and its transformation under a real change of the two amplitudes |
| [RayPhase](CQC/RayPhase.lean) | Given a positive Laurent identity, align the complex phases and use $\sum v_i^2=0$ to remove the scalar term. The phase at zero is one. |
| [RayFrame](CQC/RayFrame.lean) | The weighted bound on sums of local costs and the correction using only one measured basis |
| [RayCoordinates](CQC/RayCoordinates.lean) | Real coordinates of a pair, the complex vector associated to a normalized plane and its local quadratic forms |
| [RayGrid](CQC/RayGrid.lean) | The two explicit triples of nine-coordinate forms, their positivity, their sums and the normalized estimate |
| [RayWhitening](CQC/RayWhitening.lean) | Change of basis by Gram–Schmidt when the smaller eigenvalue is positive. The arbitrary pair estimate also treats the singular case. |
| [RaySharp](CQC/RaySharp.lean) | Explicit pairs that give equality in the proposed grid bound at every nonnegative weight ratio. This construction is independent of the upper bound. |
| [RayColumns](CQC/RayColumns.lean) | Least squared error bound for a common column direction with two real coefficients |
| [RayMeasure](CQC/RayMeasure.lean) | Binary Holevo loss with the cost correction, using the earlier spectral proof of the measurement remainder |
| [RayApplication](CQC/RayApplication.lean) | Combination with the earlier pinching inequality to bound the entropy gap in bits, allowing zero eigenvalues |
| [RayLink](CQC/RayLink.lean) | Exact values of the three constants, the bound before normalization and the normalized test of Theorem 4.1 |

The main statements are **CQC.Ray.raw_test** and **CQC.Ray.normalized_test**. Both use the following inputs.

* **GridCertificate** supplies a positive semidefinite matrix and the Laurent identity of Section 2. After rescaling by the first weight, the integer certificates cover $\beta=1,2/5$. Exchanging the grids gives $5/2$. The two 315 by 315 matrices and identities are checked by the [Python programs](../checks/square/README.md) outside Lean.
* **Blocks** and **BinaryData** specify the joint and marginal spectra, pinched blocks, conditional eigenbases and consistency of the Born probabilities. The entropy and measured information terms are defined from these inputs. The proof uses nonnegative eigenvalues and requires no lower bound on a positive eigenvalue.
* The equation **hm** identifies the three measured column Gram matrices with the first grid evaluated on the two input vectors. For the normalized formula Lean constructs an orthonormal pair spanning the input plane. Its cost in the second grid is the coordinate version of $\widehat h_R$. For a singular pair the correction is zero and **crossed_only** needs no certificate.

The identification of arbitrary physical mutually unbiased bases with the two grids and the extraction of all spectral data from a single density operator are mathematical steps outside this formalization. The equality classification, optimality limits and numerical examples are proved in the article. The unrestricted sign of the entropy gap remains open.
