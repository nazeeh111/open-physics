# Completing a codeword in the span of the Steane family

[Illustrated paper](fano.pdf) · [LaTeX](fano.tex) · [Source and exact checks](arxiv/fano.tar.gz) · [Try your own input](checks/README.md) · [Formal coverage](../lean/README.md#completing-a-codeword)

**Suppose we have already chosen one logical state. What can go next to it?** Correcting an error at an unknown site means that no pair of qubits can distinguish the encoded states, even through their superpositions. The second state is free to come from anywhere in the 128-dimensional space.

This paper answers that question completely when the first state comes from the four-dimensional complex span of [Teixeira's circle of codes](https://arxiv.org/abs/2610.00865). The circle includes the Steane and Fake Steane codes. **No three-dimensional code can share even one nonzero word with this span**, including after arbitrary invertible changes on the seven individual qubits and relabeling the sites.

This is a partial answer to [the qutrit problem](../README.md). There is no proof that a hypothetical code must share such a word.

## Where the choices come from

[Figure 1](fano.pdf#page=2) gives four explicit columns, grouped into two pairs called $U^\circ$ and $Q^\circ$. Every word in their span is uniquely $U^\circ p+Q^\circ q$, with $p,q$ two-component complex columns. Up to normalization, a word has a companion precisely when $p\ne0$ and $q=zp$ for a complex number $z$ of absolute value one. This conclusion allows an arbitrary companion and arbitrary complex amplitudes.

A logical axis means one of six lines, the two eigenlines of each of the three Pauli matrices. A companion here is the line spanned by a second, orthogonal word. Multiplying the entire second word by a phase changes no line.

| First word on the circle | Dimensions left by the transition tests | Possible companion lines after all tests |
| --- | ---: | --- |
| Away from the six axes | 1 | Exactly one |
| On an axis, $z\ne1$ | 2 | One free relative phase |
| On an axis, $z=1$ | 8 | Seven free relative phases |

The last row illustrates a trap. Many possible second states need not be mutually compatible. The [eight coordinate selectors](fano.pdf#page=6) isolate the probabilities of the eight possible strings one at a time. On two independent companions, each selector would need to compress to a scalar matrix of rank at most one. Every scalar would have to vanish, but the selectors sum to the identity on that space.

## A short route through the paper

| Question | Where to look |
| --- | --- |
| Which words have a companion? | [The circle and the three cases](fano.pdf#page=3) |
| How does one allow an arbitrary companion? | [118 directions outside the fixed space](fano.pdf#page=5) |
| How can one calculation check every complex input? | [Polynomial ranks](fano.pdf#page=7) and [the two parameter cases](fano.pdf#page=8) |
| Why must the two coefficient columns point the same way? | [Three points on a circle and a line](fano.pdf#page=10), then [the first moments](fano.pdf#page=11) |
| What does a whole family of companions look like? | [Explicit example with $z=-1$](fano.pdf#page=12) |
| What can be reused for other codes? | [General rank test](fano.pdf#page=13), [a worked matrix](fano.pdf#page=14) and [the two-direction solver](fano.pdf#page=15) |

## Test a new family

The [solver](checks/family.py) answers two separate questions. Can the whole supplied span be extended? Could even one nonzero combination of those words occur in a code? The second question can be tested without sampling coefficients. Each linear relation is multiplied by all monomials of a chosen degree, and the resulting coefficient columns form a single matrix. An exact lower bound on its rank can rule out an entire family. An inconclusive rank leaves the question open.

Run these commands from this directory, or from `anc` in the extracted archive. Only Python 3.10 or later and its standard library are needed. No files are written by the examples.

~~~sh
python3 -IB checks/examples.py axis |
  python3 -IB checks/family.py - -K 2 --json |
  python3 -IB audit/witness.py - -K 2 -d 3
~~~

This constructs a second word and checks all 21 pair erasures with a separate implementation. The checker uses reduced density matrices. The search uses Pauli operators. To try a three-dimensional target, use

~~~sh
python3 -IB checks/examples.py axis | python3 -IB checks/family.py - -K 3
~~~

To test an unrelated four-dimensional family at once, use

~~~sh
python3 -IB checks/examples.py four | python3 -IB checks/family.py - -K 2 -e 5
~~~

The last example gives rank 7168 in 7168 rows. Every nonzero word in this particular span is excluded even from a protected two-dimensional code. The example is independent of the Steane family. See the [input formats, examples and output conventions](checks/README.md) or [how to read a certificate](fano.pdf#page=16).

## Reproduction

From this repository directory, with a TeX installation providing `pdflatex`, use

~~~sh
python3 -IB checks/bundle.py --replay --audit
~~~

The program checks the source archive against the files here, typesets the paper from the archive and runs both sets of calculations in a temporary directory. Add `--match` to require identical PDF bytes in the same TeX environment. Inside the standalone source archive, run `pdflatex fano.tex` three times at the top level and the [six verification commands](checks/README.md#reproduce-the-paper) inside `anc`.

The [independent rank calculation](audit/dual.py) checks the same 36 polynomial identities using annihilating functionals. The [weight calculation](audit/spin.py) checks the spin identities in symmetric coordinates. The [binary check](audit/packed.py) uses the transpose and a different local basis. The [erasure verifier](audit/witness.py) accepts positive witnesses, including sums with exact square roots. For the verification record and file digests see [the project ledger](../VERIFICATION.md#completing-a-codeword).
