# A full-rank pair in the error kernel of a seven-qubit code

[Illustrated paper](cuts.pdf) · [Source archive](arxiv/cuts.tar.gz) · [LaTeX](cuts.tex) · [Test an input span](checks/README.md) · [Lean coverage](../lean/README.md#pair-ranks-and-cuts)

**Can seven qubits protect three states against every one-qubit error?** The [existence question](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) remains open. Here are two precise restrictions on what the errors could miss.

Start with a hypothetical code and its spin reversal. Spin reversal conjugates the amplitudes and applies Pauli $Y$ to every qubit. Include the original two spaces and all images obtained by acting on **exactly two** sites with Pauli errors. Call their orthogonal complement the pair kernel. It has [dimension zero or two](../spectrum/spectrum.pdf#page=1). A missing vector is a nonzero member of this kernel.

## One pair must have four independent rows

Pick two bits for the row label and the other five bits for the column label. This arranges the 128 amplitudes of a missing vector in four rows. [Theorem 1.1](cuts.pdf#page=1) says that for at least one of the 21 possible pairs, all four rows are independent. On that pair every nonzero measurement outcome has positive probability.

## One row and one column never suffice

Instead use three bits for the rows and four for the columns. Choose any row and any column. Together they contain 23 of the 128 entries. [Theorem 1.2 and Figure 1](cuts.pdf#page=2) show that some entry among the other 105 must be nonzero. This holds on all 35 such cuts and in every local product basis. Each of the two arms can contain arbitrary amplitudes.

## Try a moving family

~~~sh
python3 -IB checks/span.py checks/example.json --verify --explain
~~~

This example has two generators. The first three bits give the rows. As the input changes, the product row moves. The two generators have no common row direction at all. An exact polynomial calculation excludes every nonzero complex combination. A separate verifier exchanges the two sides and checks a conic equation. The [input guide](checks/README.md) accepts sparse and dense data.

| Where to start | What the pages explain |
| --- | --- |
| [3](cuts.pdf#page=3) and [4](cuts.pdf#page=4) | Why a qutrit gives lower bounds of two and three on the dimensions of restricted rows |
| [5](cuts.pdf#page=5) and [6](cuts.pdf#page=6) | Eleven forms for three qubits and what happens if one of the remaining bits is fixed |
| [7](cuts.pdf#page=7), [8](cuts.pdf#page=8) and [9](cuts.pdf#page=9) | The exceptional signs, the two-slice calculation and the lower-degree equations |
| [10](cuts.pdf#page=10), [11](cuts.pdf#page=11) and [12](cuts.pdf#page=12) | Four graphs, the 285 cases and how to verify both ranks in each |
| [13](cuts.pdf#page=13), [14](cuts.pdf#page=14) and [15](cuts.pdf#page=15) | Why four or five connected sites force full-rank pairs across their boundary |
| [16](cuts.pdf#page=16) and [17](cuts.pdf#page=17) | How vanishing product outcomes lead to a center of at most three sites |
| [18](cuts.pdf#page=18), [19](cuts.pdf#page=19) and [20](cuts.pdf#page=20) | Repeated directions, fixed bits and the four equations needed in the mixed case |
| [21](cuts.pdf#page=21) and [22](cuts.pdf#page=22) | How the checker handles changing product lines and where the existence question remains open |

## Verify and rebuild

Use Python 3.10 or newer. Only the last command needs pdfLaTeX with TikZ.

~~~sh
python3 -IB checks/ranks.py
python3 -IB checks/ranks.py --json | python3 -IB audit/ranks.py
python3 -IB audit/identities.py
python3 -IB checks/controls.py
python3 -IB checks/bundle.py --match --replay --audit
~~~

Omit `--match` on a different TeX installation. The [verification record](../VERIFICATION.md#pair-ranks-and-cuts) gives the checksums and the precise extent of the formal proofs.

**Why existence stays open.** Even a code with all 210 Pauli means zero would have zero pair kernel. These results cannot rule out that case. Every code still has to satisfy the full set of scalar compressions, which the [encoder checker](../checks/README.md) tests separately.
