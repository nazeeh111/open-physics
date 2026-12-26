# Support of individual words in a seven-qubit qutrit code

[Paper](support.pdf) · [LaTeX](support.tex) · [Source archive with verification programs](arxiv/support.tar.gz) · [Proof checks](checks/README.md) · [Lean coverage](../lean/README.md#individual-codewords) · [Problem](../README.md)

Assume a three-dimensional complex subspace of seven qubits corrects an arbitrary error on one unknown qubit. Pick any nonzero vector in that subspace. Choose any orthonormal basis at each qubit. In the resulting basis of 128 product vectors, **at least eleven coefficients must be nonzero**. In a pure code, where the 210 error means vanish, **at least sixteen must be nonzero**. For a normalized word in a pure code at most one basis outcome can attain probability 1/8.

The first bound permits arbitrary error means. It applies to superpositions of proposed logical basis states, even when the other two logical directions have full support. The counts refer to expansion in a common tensor product of seven orthonormal bases. They give no such bound on the unrestricted tensor rank. Existence of the code remains open.

## Proof

* The [cube estimates](cube.tex) use two averages of the overlap of sign vectors. A four-point configuration must occur in any support of size at most ten. A bit translation and a permutation of the seven sites give two possible configurations.
* The [linear argument](directions.tex) tests the other two logical directions against the chosen word. A change of scale on the coordinates simplifies the zero equations. All probability comparisons retain the original scale. Out of 2,900 support classes, 2,844 leave too few coordinates, 55 violate a strict inequality, and one needs a separate [complex amplitude argument](exception.tex).
* In the [pure case](pure.tex), two outcomes attaining 1/8 would yield a sharp logical measurement on three sites. One attaining that probability leads to a covering by triples. If no outcome attains it, every two-bit cell needs at least three strings. Generating the seven binary columns and testing transitions excludes sizes through fifteen.

A choice of representative uses only relabelings that preserve the question about support. No symmetry of a solution is assumed. The earlier [Gram and axis bounds](../axes/axes.pdf) and [Pauli and measurement exclusions](../paper/qutrit.pdf) are inputs to the proofs. The [references](references.tex) credit those results and related work.

## Reproduction

Use Python 3.11 or newer and a C++17 compiler with signed 128-bit integers. The following commands run the main calculation, a second elimination using signed Pauli shifts and the controls on the Steane code and damaged inputs.

```sh
python3 -IB checks/run.py --direct
python3 -IB checks/negative.py
```

The [independent column check](audit/columns.cpp) fixes the first four columns up to their symmetries in a single step. It keeps the remaining three columns labeled. Run with assertions enabled.

```sh
c++ -O3 -ftrapv -std=c++17 audit/columns.cpp -o columns
./columns
```

Every size should print `passBoth 0`. See [verification details](checks/README.md) for the different intermediate counts.

With pdfLaTeX installed, `python3 -IB checks/bundle.py` checks each archived file against the working tree and builds from a fresh extraction. Add `--match` in the same TeX environment to require the identical PDF. Use `--replay` to run the primary checks and controls from the extraction. In a separate extraction the LaTeX entry point is `support.tex` and the verification programs are in `anc/checks` and `anc/audit`.
