# Can pair measurements rule out a seven-bit outcome?

[Read the paper](marginals.pdf) · [LaTeX](marginals.tex) · [Source and checks](arxiv/marginals.tar.gz) · [Verification guide](checks/README.md)

**The pair data would leave every string possible.** Suppose a three-dimensional subspace of seven qubits corrects any single-qubit error. Choose a measurement basis for each qubit. Keep the 21 pair histograms and discard the seven-bit samples.

The [first theorem](marginals.pdf#page=1) says the histograms are compatible with a joint distribution that assigns each of the 128 strings at least **1 in 32 billion**. This is a guaranteed floor for one compatible distribution. A particular input can give a particular string probability zero. Its amplitude is a single linear functional on a three-dimensional space.

Whether any such encoding exists [remains open](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/).

## Why the pairs can hide a constraint

Consider six equally likely strings.

~~~text
001   010   011   100   101   110
~~~

Every pair gives the same table.

| First bit | Second bit 0 | Second bit 1 |
| --- | ---: | ---: |
| 0 | 1/6 | 2/6 |
| 1 | 2/6 | 1/6 |

All four entries are positive. Yet **any** joint distribution with these pair counts must omit 000 and 111. The expected number of disagreeing pairs is $3\cdot 2/3=2$. Three bits can have at most two disagreeing pairs. They must attain that maximum on every sample. [The cube diagram](marginals.pdf#page=2) shows both omissions.

The paper excludes this obstruction on any triple of measured qubits. It also checks every other way the full set of pair histograms could force an outcome to be absent.

## What changes for quantum interactions?

A Hamiltonian assigns energies to quantum states. When its terms commute, their observables can be measured together. For each commuting family acting on one or two qubits at a time, [Theorem 2.1](marginals.pdf#page=3) constructs a single full-rank state with all the family's expectations. The [interaction graph](marginals.pdf#page=4) shows how to combine classical signs at some sites with conditional quantum states at others.

It follows that **no single codeword can be a ground state of a nonconstant sum of commuting one- and two-qubit terms**. The same holds at the top energy. This excludes containment in a larger ground space as well. The result does not supply one state that reproduces every noncommuting observable.

## A short route through the argument

| Question | Where to look |
| --- | --- |
| How do the pair statistics become a finite list of inequalities? | [Encoding signs as cuts](marginals.pdf#page=5) and [all seven exceptional rows](marginals.pdf#page=6) |
| Which restrictions on outcomes need a new test? | [Ordinary and weighted sums](marginals.pdf#page=7) and [the two histograms](marginals.pdf#page=8) |
| How do we bound small probabilities without assuming an exact zero? | [The norm estimates](marginals.pdf#page=8), [the integer sums](marginals.pdf#page=10) and [the five margins](marginals.pdf#page=11) |
| What does one entry in the data actually test? | [Worked example](marginals.pdf#page=12) and [the double weight](marginals.pdf#page=13) |
| What does the proof leave open? | [Consequences and limits](marginals.pdf#page=15) |

## Reproduction

Run these commands from the paper directory. Python 3.11 or newer suffices for the primary proof and the independent facet check. The last command also needs Clang or GCC with C++17 support.

~~~sh
python3 -IB checks/verify.py
python3 -IB audit/catalog.py
python3 -IB audit/run.py
~~~

The [main calculation](checks/verify.py) expands determinants. The [direct calculation](audit/independent.py) expands [individual vectors](audit/cells.cpp). They separately check the bounds and compare all 49,650 nonzero coefficient records by digest. The [table check](checks/printed.py) reads the LaTeX files to catch transcription errors.

The [source archive](arxiv/marginals.tar.gz) includes the proof data and both implementations. The [build program](checks/bundle.py) can extract, compile and verify the archive with `python3 -IB checks/bundle.py --audit` when pdfLaTeX is installed.

The [Lean module](../lean/Q733/PairMarginals.lean) proves the distribution construction given the facet hypotheses and verifies several scalar bounds. The classification, tensor identities and coefficient calculations have separate proofs and checks.

## The original problem

The argument accepts arbitrary complex subspaces and nonzero error averages. Averages of tensors are used to check candidate inequalities. They impose no symmetry on the encoder. Pure codes would give uniform pair statistics, so they pass this necessary condition immediately. A construction or a general proof of impossibility would still need to handle all 210 simultaneous Pauli tests. See the [project index](../README.md) and [prior work](../PRIOR.md).
