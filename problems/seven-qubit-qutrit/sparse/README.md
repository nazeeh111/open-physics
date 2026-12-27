# How many outcomes would one encoded state need?

[Read the paper](sparse.pdf) · [LaTeX](sparse.tex) · [Source archive with both verification programs](arxiv/sparse.tar.gz) · [Verification guide](checks/README.md) · [Lean coverage](../lean/README.md#measurement-support-and-stabilizer-nullity) · [Full problem](../README.md)

**It is still unknown whether seven qubits can protect one qutrit against an arbitrary single-qubit error.** This paper gives two ways to rule out proposed states for a pure code. In a pure code, every pair of qubits has the completely mixed state on every input.

## Choose one input

Measure each of the seven qubits in any local orthonormal basis. There are 128 possible strings of seven bits. For a pure code protecting a qutrit, **at least 19 strings would have positive probability**. The same bound applies if you change the input, rotate the seven measurement bases, or do both.

For example, three independent parity equations would leave only $2^{7-3}=16$ strings. A single encoded state satisfying those equations would be enough to rule out the code.

There is also a restriction on measurements along different axes. Suppose some encoded state has a definite answer for each of five independent Pauli checks. If such a state exists, those checks must commute. Their joint eigenspace has dimension four. **Even one encoded state cannot lie in such a space**, including after arbitrary local rotations. Equivalently every encoded state has stabilizer nullity at least three in every local basis.

## Why counting the outcomes alone is insufficient

One state can have completely mixed pairs without being part of a code. Encoding a qutrit requires two more independent directions. The proof asks whether a proposed first state leaves room for both.

* The [array search](arrays.tex) keeps all possible sizes and weights of the outcome groups under consideration. Equal probabilities for individual strings are never assumed. In the two remaining 17-outcome arrays, a pair of adjacent strings would have combined probability exactly one eighth. Measuring the differing qubit in a suitable basis would violate an [earlier strict bound](../probability/probability.pdf).
* For sixteen and eighteen outcomes, the proof covers continuous choices of [complex phases](phases.tex), including [terms of unequal length](eighteen.tex). In the harder cases the equations force every two-by-two determinant of the remaining columns to vanish. That would make the two columns dependent.
* For the [five Pauli checks](checks.tex), the search covers 10,668 planes of graph labels. Only one proposed state has to satisfy the checks. The proof transports the physical errors into each [remaining family](equators.tex) and again tests the two companion directions.

For arbitrary complex codes, each tested Pauli may have a nonzero expectation shared by all inputs. The general [eleven-outcome bound](../support/support.pdf) and the [two-dimensional stabilizer exclusion](../paper/subspace.tex) still apply. The stronger restrictions in this paper require purity. A proof of nonexistence would need to deal with codes that evade the restrictions, including pure codes whose every word has a larger support.

## Reproduction

From this directory use Python 3.11 or newer and a C++17 compiler with signed 128-bit integers. The commands use exact arithmetic. See the [guide](checks/README.md) for how to replay individual stages and for the role of the earlier cited results.

~~~sh
python3 -IB checks/run.py
python3 -IB checks/verify.py
python3 -IB checks/eighteen.py
python3 -IB audit/extra.py
python3 -IB checks/equator.py
python3 -IB audit/exterior.py
python3 -IB checks/damage.py
~~~

The same checks are in the `anc` directory of the source archive. To reconstruct the paper in the repository, run `python3 -IB checks/bundle.py`. Add `--match` to check PDF bytes in a matching TeX environment or `--replay --audit` to run both verifications from the extracted files. The source archive can also be compiled directly from `sparse.tex` with pdfLaTeX.
