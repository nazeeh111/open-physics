# Local fields and pair constraints for a qutrit in seven qubits

[Illustrated paper](fields.pdf) · [LaTeX](fields.tex) · [Source and exact checks](arxiv/fields.tar.gz) · [Test your own span](checks/README.md) · [Lean coverage](../lean/README.md#local-fields-and-pair-constraints)

**Can seven qubits protect a qutrit?** The [existence question](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) remains open. This paper proves two necessary conditions for an arbitrary complex code, allowing nonzero error averages.

## What survives a one-qubit measurement?

Choose any one of the seven qubits and measure it in any basis. Keep the two unnormalized vectors on the remaining six qubits. Spin-reverse the second vector by complex conjugation followed by a Pauli $Y$ on each of the six sites. Call the resulting two vectors $x,y$. Their squared lengths add to one.

Take a complex linear combination $L$ of the identity and the eighteen one-qubit Pauli operators on the remaining sites. Normalize the sum of the squared absolute values of the coefficients to one. [Theorem 1.1](fields.pdf#page=1) gives

$$
\|Lx\|^2+\|Ly\|^2 > \frac1{40}.
$$

So no such field can kill both conditional vectors. This holds for every logical input. Spin reversal here is a mathematical operation in the test.

## Can the code and its errors miss a state?

Start with the code and its spin reversal. Include all states obtained by applying a Pauli error to exactly two qubits of either space. The perpendicular space is called the **pair kernel**. An [earlier result](../spectrum/README.md) bounds its dimension by two. It could be zero.

[Theorem 1.2](fields.pdf#page=2) tests a proposed missing vector by drawing a graph. For each pair of sites, arrange the amplitudes into four rows, one for each two-bit outcome. There are 32 columns, one for each choice of the other five bits.

* Join the sites if some linear combination of the four rows vanishes and the four coefficients form an invertible two-by-two matrix. This is a forbidden entangled measurement outcome.
* If the graph is connected, the state cannot be missing.
* If six sites are connected, each pair joining the seventh site to those six must have rank four. Even a single row relation on one of those pairs excludes the state.

This restriction applies to a possible state **outside** the code. For a pure code the pair kernel is already zero. [Page 15](fields.pdf#page=15) explains why this leaves existence open.

## Test infinitely many combinations at once

~~~sh
python3 -IB checks/graph.py checks/example.json --verify --explain
~~~

The example asks about the span of four states. Six sites share 15 entangled constraints. The other pairs have no common constraint. A different row relation can hold for each choice of the four amplitudes. The test checks 35 sums with repetitions to prove that such a relation always exists. The verifier reaches the same conclusion by multiplying polynomials. Both exclude the entire span, even though it contains a vector of border rank four.

| Read the proof | What to look for |
| --- | --- |
| [Page 3](fields.pdf#page=3) and [page 4](fields.pdf#page=4) | How pair measurements determine the new matrix, including imaginary entries |
| [Page 5](fields.pdf#page=5) and [page 6](fields.pdf#page=6) | Where the strict threshold comes from |
| [Page 7](fields.pdf#page=7) and [page 8](fields.pdf#page=8) | Why connected constraints permit symmetric coordinates for the tested vector |
| [Page 9](fields.pdf#page=9) and [page 10](fields.pdf#page=10) | The fixed-qubit case and the reduction for seven symmetric sites |
| [Page 11](fields.pdf#page=11) and [page 12](fields.pdf#page=12) | A determinant obstruction and two shifted vectors in one line |
| [Page 13](fields.pdf#page=13) and [page 14](fields.pdf#page=14) | Why the grid covers every superposition and how the verifier checks it |

## Reproduction

The graph checks use only Python 3.10 or later and the standard library. The [input guide](checks/README.md) explains sparse and dense formats, complex numbers, results and limitations. The following commands run the tests and rebuild from the extracted LaTeX archive. Only the last command requires pdfLaTeX with TikZ.

~~~sh
python3 -IB checks/controls.py
python3 -IB audit/fields.py
python3 -IB checks/bundle.py --replay --audit --match
~~~

A byte comparison needs the same TeX environment. Omit `--match` to verify and compile on another installation. The [verification record](../VERIFICATION.md#local-fields-and-pair-constraints) lists the checksums and the limits of the formal proofs.
