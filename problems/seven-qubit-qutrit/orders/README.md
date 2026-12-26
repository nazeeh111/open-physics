# Transversal groups of a qutrit in seven qubits

[Paper](orders.pdf) · [LaTeX](orders.tex) · [Source and certificates](arxiv/orders.tar.gz) · [Data format](checks/README.md) · [Lean coverage](../lean/README.md#transversal-groups) · [Open problem](../README.md)

**Necessary conditions.** Suppose an unassisted complex three-plane in seven qubits detects all 210 Pauli errors of weights one and two. Every product of one-qubit unitaries preserving the plane would square to a scalar on the whole physical space. One local change of bases puts all the products simultaneously into commuting Pauli form up to phase.

| Action | Bound on the group order modulo phase |
| --- | ---: |
| Products acting on the logical qutrit | 4 |
| Products acting on all seven qubits | 8 |
| Products acting on all seven qubits, for a pure code | 4 |
| Products combined with permutations, on all seven qubits | 576 |

No construction is assumed. The earlier [order bound](../paper/gates.tex) allowed orders three, four and six. Squaring reduces six to three. The [case reduction](spectra.tex) diagonalizes the proposed gate and resolves its eigenspaces, including distinct eigenvalues on the logical space. It requires no symmetry of a general encoder. A group consisting only of the identity is still possible under this theorem. The unrestricted existence question stays open.

## Reproduction

Run the following from this directory with Python 3.11 or later. The first two checks use only the standard library. The last command independently screens the order-three and order-four cases starting from all 128 physical strings and solving rational stationarity equations.

```sh
python3 -I -B checks/run.py
python3 -I -B checks/negative.py
python3 -I -B audit/charge_check.py
```

The second calculation of the certificate sums needs a C++17 compiler with signed 128-bit integers and overflow builtins. To run both calculations and compare every signed coefficient, use the following in place of the first command.

```sh
python3 -I -B checks/run.py --direct
```

To build from the bundled files and include all the checks in one run, use the following with pdfLaTeX available.

```sh
python3 -I -B checks/bundle.py --direct
```

The bundle contains six LaTeX files and thirteen ancillary files. The latter include the three uncompressed JSON tables under `anc/checks`. The repository keeps those tables compressed. The build compares each member with the corresponding file before compiling in an isolated directory. Add `--match` to require the same PDF bytes in a matching TeX environment. Use `--write` to rebuild the archive and PDF from the source files.

## What the calculations certify

The [two-copy check](checks/pairs.py) proves nine exact identities, one per row of Lemma 3.1. Each would force a positive constant plus a sum of nonnegative terms to vanish. The [two remaining cases](cubic.tex) use three copies. The residuals are bounded after collecting the coefficients of the averaged monomials.

| Order and logical residues | Signed coefficients | Residual bound | Strict margin |
| --- | ---: | ---: | ---: |
| 3 with 022 | 1,993 | Sum of absolute values 18,887,742 | 999,889,846,688,656 |
| 4 with 013 | 3,450 | Sum of squares 2,125,572,036,592,917,380,548 | 659,652,141,572,935,828,279,363,285 |

In the first row the all-zero entry is forced to be 1/18. In the second row distinct representatives use distinct entries of a tensor cube whose squared Frobenius norm is 27. Those facts convert residual bounds into contradictions. Neither margin depends on numerical optimizer tolerances.

The [second expansion](audit/expand.cpp) uses signed decimal limbs. The [driver](audit/direct.py) reads the same certificates, translates the output to the primary labels, and requires coefficient-by-coefficient agreement. The independent [case check](audit/charge_check.py) also recovers the seven order-three and four order-four cases before the certificate step. The formal proofs cover selected matrix and group arguments and the inequalities applied to the exact aggregates. The [verification record](../VERIFICATION.md#transversal-groups) gives digests and limits.

## Inputs and credit

The proof uses the [earlier necessary conditions](../paper/qutrit.pdf) and the [pure-code kernel bound](../axes/axes.pdf). The [prior work record](../PRIOR.md) distinguishes the statements about common eigenspaces in Physics Commons from the logical gate problem. The manuscript credits the prior authors and describes the role of OpenAI Codex in the mathematics, independent checks, implementation and writing.
