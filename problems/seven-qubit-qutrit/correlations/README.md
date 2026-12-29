# How much can a pair of qubits reveal?

[Read the paper](correlations.pdf) · [LaTeX](correlations.tex) · [Source and checks](arxiv/correlations.tar.gz) · [Exact calculation](checks/README.md)

**If a single qubit has a bias, some pair must have a correlation that the individual biases cannot explain.** This is a necessary condition on a proposed seven-qubit encoding of a qutrit. Whether such an encoding exists [remains open](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/).

## A measurement you can picture

Measure $Z$ on a qubit. Its two outcomes are $+1$ and $-1$. Their average is the difference between their probabilities. The other two Pauli axes, $X$ and $Y$, give two more such numbers.

On a pair, record the product of the signs. There are nine ways to choose the axes. The average product can differ from the product of the averages. That difference is the connected correlation in those axes. It can be present even in a state with no entanglement between those qubits.

For an exact code, all these averages would be independent of the logical input. We can measure them on any one encoded state.

| Measurements | Number | What to add |
| --- | ---: | --- |
| One axis on one qubit | $7\times3=21$ | Square each average and sum to get $A_1$. |
| One axis on each of two qubits | $\binom72\times9=189$ | Square each average product and sum to get $A_2$. |

[Theorem 1.1](correlations.pdf#page=1) gives

$$
\sqrt{A_2}\ \ge\ \frac{10000}{3333}\, A_1.
$$

If every pair were in a product state, ordinary Cauchy–Schwarz would instead give $\sqrt{A_2}\le\sqrt{3/7}\,A_1$. The two statements meet only when $A_1=A_2=0$, the pure-code case. This term means that every one- and two-qubit marginal is maximally mixed.

For instance, take $A_1=0.10$ for an illustration. The code would require a pair norm greater than $0.30$. Product states could account for at most $0.066$. The Euclidean length of the list of connected correlations would exceed $0.234$. The example makes no assertion that the proposed value of $A_1$ occurs.

## A short route through the paper

| Page | What to look for |
| --- | --- |
| [2](correlations.pdf#page=2) | The green region shows what two necessary tests leave open. Product marginals lie below the dashed line. |
| [3](correlations.pdf#page=3) | The choice of a single parameter turns a polynomial inequality into the theorem, including the case of zero pair weight. |
| [4](correlations.pdf#page=4) | The three diagrams show how the Pauli axes are matched. Two changes of axis produce a determinant sign. |
| [5–7](correlations.pdf#page=5) | A triple can change one site or change two axes. [Figure 3](correlations.pdf#page=7) counts the same cross terms in two different ways. |
| [9–10](correlations.pdf#page=9) | The [complete table](correlations.pdf#page=10) and its worked example explain how to turn short integer vectors into positive tests. |
| [11–12](correlations.pdf#page=11) | The identity is recovered by a linear solve over the rationals. [The second calculation](correlations.pdf#page=12) checks the signs from Pauli actions on bits. |

## Reproduction

From this folder, use Python 3.10 or later. No solver, external data or Python packages are needed for the proof.

    python3 -IB checks/reconstruct.py --compare
    python3 -IB checks/verify.py
    python3 -IB audit/pauli.py
    python3 -IB audit/contractions.py

The [first program](checks/reconstruct.py) can recover the unique solution from the printed directions without reading the multipliers. Remove the final flag to try that version. The [integer checker](checks/verify.py) and the [Pauli calculation](audit/pauli.py) use different ways to expand a test. A [separate example check](audit/contractions.py) tests the tensor formulas on four states, including a dense complex input.

The [verification guide](checks/README.md) explains the files and how to rebuild the typeset paper. The [Lean module](../lean/Q733/Correlation.lean) covers scalar steps under stated hypotheses. The tensor derivations and finite certificate are separate from that formalization.

## What is left

The proof permits arbitrary complex amplitudes, nonzero Pauli means and a possibly singular error Gram matrix. Selecting a three-dimensional subspace of a larger code preserves the 210 scalars. Averaging is applied to products of expectations from one image of the code. The subspace need not be invariant.

The result excludes impure encodings with all pairs in product states. It leaves pure encodings and impure ones meeting the required correlation bound. The [project index](../README.md) describes other necessary conditions and the precise existence question.
