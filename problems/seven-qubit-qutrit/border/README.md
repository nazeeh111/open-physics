# Tensor border rank in the pair kernel of a seven-qubit code

[Read the paper](border.pdf) · [LaTeX](border.tex) · [Source and checks](arxiv/border.tar.gz) · [Test a plane](checks/README.md) · [Lean coverage](../lean/README.md#tensor-border-rank)

**A missing direction would need at least four product terms, even in a limit.** The [existence question](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) remains open. This result concerns vectors perpendicular to a family of error images. It constrains any hypothetical code, including one with nonzero Pauli averages and no symmetry.

## What is a missing direction?

Start with the three-dimensional code and its spin reversal. Include both spaces themselves. Apply each of the 189 Pauli errors that touch exactly two qubits to both spaces and take the span of all the results. A vector perpendicular to this span lies in the **pair kernel**.

The [pair spectrum theorem](../spectrum/README.md) shows that this exercise can leave at most two of the 128 dimensions missing. It may leave none. For example, if all pair averages vanish, the operator in the theorem is three times the identity.

## Why take limits?

A product is a tensor of seven individual qubit states. Consider the difference between two such products

$$
\frac{(|0\rangle+t|1\rangle)^{\otimes 7}-|0\rangle^{\otimes 7}}{t}.
$$

As $t$ approaches zero the two coefficients grow without bound. The vector approaches the sum of all seven strings containing one excitation. Thus a formula using just two terms before the limit can lead to many visible terms afterward. [Theorem 1.1](border.pdf#page=2) rules out every nonzero limit of sums of three product states as a missing direction.

## A calculation that covers infinitely many vectors

Give the [plane checker](checks/README.md) three independent states. It computes a rank for each state and another rank using the same errors on all three at once. A drop of exactly three, together with three independent spin rows, means that only the individually possible directions can contribute to the intersection with the pair kernel.

| Example | Individual ranks | Joint rank | Conclusion |
| --- | --- | --- | --- |
| [Bell pair and two products](border.pdf#page=6) | 34, 29, 29 | 89 | Every nonzero combination is excluded. Their sum has border rank four. |
| [Dense input](border.pdf#page=7) | 124, 29, 29 | 179 | Every nonzero combination is excluded. The first generator has border rank at least eight. |
| [Equal single excitations and two products](border.pdf#page=15) | 50, 29, 29 | 104 | The plane test is inconclusive. It needs 105 here. |

All conclusions of exclusion also hold after applying the same invertible one-qubit changes to the three generators. The proof uses these changes to calculate ranks and tests the physical inner products separately.

## Reading the proof

| Question | Where to look |
| --- | --- |
| Which hypotheses are used? | [The code equations](border.pdf#page=1) and [two earlier results](border.pdf#page=2) |
| Why do the two ends of the seven-bit cube matter? | [The 29, 70, 29 split](border.pdf#page=3) |
| What can one infer from the three ranks? | [The plane theorem](border.pdf#page=4) and [three edge differences](border.pdf#page=5) |
| Why does the logical dimension matter? | [The doubled signs and the bound of 121](border.pdf#page=6) |
| How can three products converge? | [The four forms](border.pdf#page=7) and [the two pair patterns](border.pdf#page=8) |
| What if some of the factors already coincide? | [The three-term argument](border.pdf#page=9) and [the exceptional triangle](border.pdf#page=10) |
| Where is finite arithmetic needed? | [The tangent sums](border.pdf#page=11) and [seven exceptional cases](border.pdf#page=12) |
| How are arbitrary directions on a distinguished qubit handled? | [Repeated lines](border.pdf#page=13) and [five distinct lines](border.pdf#page=14) |
| How are the calculations checked? | [The two exact methods](border.pdf#page=15) and [references](border.pdf#page=16) |

## Reproduction

Run these commands here with Python 3.11 or newer. They need only the standard library.

~~~sh
python3 -IB checks/limits.py
python3 -IB audit/ranks.py
python3 -IB checks/controls.py
python3 -IB checks/plane.py checks/example.json | python3 -IB audit/plane.py checks/example.json -
~~~

The first two commands independently generate 64 cases and print a common digest. The [input guide](checks/README.md) explains the output, including inconclusive tests. To extract the source package, compile it with pdfLaTeX and replay the bundled calculations, use

~~~sh
python3 -IB checks/bundle.py --replay --audit
~~~

The [proof](border.pdf), the [verification record](../VERIFICATION.md#tensor-border-rank) and [formal coverage](../lean/README.md#tensor-border-rank) identify what each check establishes. The paper credits OpenAI Codex assistance. No code matrix or unrestricted impossibility proof is claimed.
