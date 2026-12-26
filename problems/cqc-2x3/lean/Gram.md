# Exact matrix certificates in Lean

[GramPacked](CQC/GramPacked.lean) and [GramLift](CQC/GramLift.lean) give verification procedures for the integer matrices used in the two cap comparisons and the ten small-square comparisons in the [paper](../paper/cover.tex). They can handle singular forms. The conclusion for the matrix $H$ decoded from a generated module is

$$
\forall z\in\mathbb C^n,\qquad
\sum_{i,j} H_{ij}\operatorname{Re}(\overline{z_i}z_j)\ge 0.
$$

This is a statement about a real quadratic form on complex inputs. The displayed statement does not assert symmetry for arbitrary arrays, or any identity between the form and a particular trace polynomial. The [two endpoint proofs](CapProof.md) supply the cap polynomial identities separately from the positivity tests. See [Weyl.md](Weyl.md) and [Edge.md](Edge.md) for the cap reduction.

## What the kernel verifies

* Entries use 224-bit digits with offset $2^{223}$ and a separating digit after each row. The proof establishes coefficient recovery from the integer codes. A proposed factor $L$ and the decoded matrix $A$ must satisfy
  $A=LL^{\mathsf T}+2^{109}I+E$ with $|E_{ij}|\le 2^{100}$. The proof uses the masks, an exact residual calculation, and bounds that rule out carries. The tested size is at most 256. The elementary inequality $2|s t|\le s^2+t^2$ bounds the negative contribution of the residual. The argument is applied to real and imaginary parts separately.
* For an integer column map $R$ the second checker verifies the full matrix $H=R^{\mathsf T}AR$. The output may have lower rank than its dimension. Every entry, including the off-diagonal entries involving omitted indices, is covered by the two rectangular products. The argument is valid for arbitrary complex columns. [GramAcceptance.lean](GramAcceptance.lean) tests a singular example with a specified kernel vector, a negative leading diagonal, and an altered output digit.
* The cap generators use the sparse maps in the H00 and H01 data and multiply the integer numerator matrices by $2^{80}$. The small-square generators recover four sets of eleven integral relations across ten vertices. Each uses a 64-dimensional principal block and a map to recover the 75-dimensional matrix. Here the scale on the integer numerators is $2^{104}$. Relative to the rational forms, each scale must also be multiplied by the corresponding positive file denominator. In both cases these positive factors leave the sign unchanged. The classification by rank in the [original small-square check](../checks/cover/small.py) is separate.
* Python checks the three archive digests and positivity of all denominators, proposes the arrays, checks the input layout and verifies the four shared sets of relations. Lean checks the numbers in the generated modules, including the agreement of the full arrays with the lifted arrays. The relationship between compressed data files and generated source is checked by reproducible generation outside Lean. File hashes are reproducibility aids. They are never premises of a theorem.

## Running the checks

Use the pinned Lean 4.19.0 Lake project and Python 3.10 or newer. From this directory, first check the general theorems and small examples.

~~~sh
lake build CQC.GramLift
lake env lean -s131072 -DwarningAsError=true GramAcceptance.lean > gram-check.txt
cmp gram-check.txt gram-axioms.txt
~~~

For a complete generated replay choose a new output directory beside this Lake project.

~~~sh
lake env python3 gram/replay.py ../matrix-replay
~~~

Use `--group GramH00Block0` for one cap form, `--group GramSmall00Block0` for one singular output, or `--group cap` and `--group small` for the two families. The optional `--generate-only` stops after checking the [source manifest](gram/manifest.sha256). The optional `--reduced-only` omits the lifting proofs. An unrestricted run is required to verify all cases. Generating the manifest alone does not verify even one. The full replay elaborates 54 pairs of generated modules, saves their compiler logs and checks the printed dependencies. The [general audit](gram-axioms.txt) is distinct from those run-specific reports.

The witness data come from the [original certificate archive](../checks/cover). Nazeeh Abdul-Hadi directed the investigation. Codex developed and tested the Lean verification and the witness conversion. The companion formalization supplied the signed analytic reductions. These files are a step toward formalizing the computer-assisted proof.
