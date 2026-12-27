# Product probabilities in a seven-qubit qutrit code

[Paper](probability.pdf) · [LaTeX](probability.tex) · [Source archive and verification programs](arxiv/probability.tar.gz) · [Verification guide](checks/README.md) · [Lean coverage](../lean/README.md#product-probabilities) · [Problem](../README.md)

Suppose seven qubits could encode one logical qutrit and correct an arbitrary error on one unknown site without assistance. For any fixed outcome in a product of local orthonormal bases, the largest probability over all inputs is the corresponding diagonal entry of the code projector. The results bound this probability in **every** such basis.

| Hypotheses | Necessary bound for one outcome |
| --- | --- |
| Arbitrary complex encoder, including nonzero means | Strictly below $0.167729$ |
| Pure code, with all 210 error means zero | Strictly below $1/8-10^{-9}$ |
| Pure code, also with all first-order spin-reversal pairings zero | Strictly below $0.119613$ |
| Uniform measured pairs in a fixed basis | At most $1/8$, with at most one equality in that basis across all inputs |

No symmetry of the subspace is assumed. These are necessary conditions. The unrestricted problem remains open.

## Why the pure bound is strict

For one state with uniform measured pairs, the mean squared deviation of the weight from four is two. An outcome of probability $1/8$ at zero accounts for all of it, so the rest of the state must have weight four. The [two-phase examples](family.tex) attain this probability and have all two-site marginals maximally mixed.

An encoding of a qutrit would need two more directions. Even within $10^{-9}$ of equality, their weight-six and weight-five components would give [two planes](layers.tex) with opposite Rayleigh bounds for a Hermitian matrix on pairs of sites. Four eigenvalues of magnitude greater than $1.99$ would force the trace of its fourth power above $62.5$. The [integer expansion](four.tex) bounds that trace below $62.5$.

The [two-copy identities](two.tex) supply the unrestricted estimate and the weight-five lower bound used in this argument. The [fixed-basis proof](unique.tex) treats two inputs attaining equality at different strings and allows nonzero means in other directions. It invokes the earlier exclusion of a weight-three logical Pauli in the [sharp measurement argument](../paper/readout.tex).

## Reproduction

From this directory, run the primary and independent programs with Python 3.11 or newer and a C++17 compiler. They need only the standard library and the integer data listed in the [verification guide](checks/README.md).

~~~sh
python3 -IB checks/run.py
python3 -IB checks/verify.py
~~~

Use the same commands with `anc/checks` in the source archive. The main TeX file is `probability.tex`. In the repository `python3 -IB checks/bundle.py --match` compares the archived files, compiles the extracted manuscript three times and checks the PDF bytes in a matching TeX environment. Use `--replay --audit` to run the proof checks from that extraction.
