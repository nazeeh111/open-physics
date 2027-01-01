# Paired inputs and spin-zero codes under qubit depolarizing noise

[Read the supplement](main.pdf) · [LaTeX source](main.tex) · [Companion paper](../paper/capacity.pdf) · [Main question](../README.md)

Open Physics · Research draft · 1 January 2027

Fix a pairing of the qubits. Each site can look completely random to someone holding **all the other pairs together**, while its own partner still carries information about it. Theorem 1 rules out positive coherent information on every input with this property when the Bloch multiplier $t$ is at most $0.677$. This includes arbitrary mixtures of products of maximally entangled pairs. The two local bases may change across the mixture.

The noise convention is total nonidentity Pauli probability $q$, so $t=1-4q/3$. The paper uses natural logarithms. At $q=4873/20000$ the multiplier is $10127/15000$.

## What the bounds cover

| Input family | Bound on coherent information | Noise model |
|---|---|---|
| Each site is maximally mixed and independent of everything outside its pair | Nonpositive, strictly negative for mixed inputs | Independent uses at $0\le t\le0.677$ |
| Relative entropy to such a state is $o(n)$ | At most $o(n)$ | Independent uses in the same range |
| Mixture of normalized spin-zero projections of products from the fixed four-letter Bell basis | At most $O(\log n)$ | All three models at $q=4873/20000$ |
| Normalized projector onto the span of any subfamily of those projections | At most $O(\sqrt n)$, even at exponential rank | All three models at the same noise |

The three models are independent qubit depolarization, a uniform Pauli error of weight $\lfloor nq\rfloor$, and the channel on spin zero determined by the permutation diagram $(n-3r,r,r,r)$ with $r$ nearest to $nq/3$. The pairing is fixed within each application and may change with the block length $n$.

Projection can destroy the marginal condition in Theorem 1. Theorem 2 treats a fixed Bell basis consisting of the singlet and its three Pauli translates, using a separate measurement of the environment. Section 6 explains why controlling a mixture alone need not control the normalized projector onto its span. On four pairs, for example, three projected words give mixture eigenvalues $1/6,5/12,5/12$ while the normalized projector has three equal eigenvalues.

**The unassisted quantum capacity at this noise remains open.** Equation (8) of the supplement and Theorem 12.1 of the companion paper require a maximum over every spin-zero subspace at $n=60000j$ and $r=4873j$. A general subspace need not be spanned by a subset of the projected words.

## Run the checks

From this directory, use Python 3.11 or newer with assertions enabled. All three files use the standard library.

```sh
python3 -B pair_bounds.py
python3 -B bell_bounds.py
python3 -B pair_examples.py
```

- [Pair curvature](pair_bounds.py) checks the mixing constant and six polynomial lower bounds with exact rational arithmetic. The six rows each report 11 strictly positive coefficients. At the target the certified coefficient in Theorem 1 is $1/250$.
- [Bell products](bell_bounds.py) checks both Fisher comparison polynomials and solves the projection example in the eight-qubit computational basis exactly. The projected Gram matrix has diagonal $2/15$ and off-diagonal $-1/30$ before normalization. Exact integer determinants test the tensor construction through seven triplet positions, ending at invariant rank 36. The separate Pauli and Fourier amplitude calculations use double precision.
- [Two-site examples](pair_examples.py) builds the receiver and environment matrices directly at both multipliers. Four examples satisfying the marginal condition pass the spectral bound to tolerance $10^{-10}$. As a negative control, a coherent purification keeps the pair marginal fixed and violates the side-register condition. Its local difference $S(ER)-S(BR)$ is about $-0.14123$ at the target, compared with zero for the classical flag.

The finite checks test the scalar certificates and selected instances of the constructions. The proofs for arbitrary lengths are in the manuscript.

## Rebuild the PDF

Use pdfLaTeX with AMS classes, AMS math, Latin Modern, geometry, booktabs, microtype, TikZ, hyperref and bookmark. Both figures are drawn in the source. No bibliography program or external figure file is needed. The reference build uses TeX Live 2026.

```sh
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
build="$(mktemp -d)"
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -file-line-error \
    -interaction=nonstopmode -output-directory="$build" main.tex || exit 1
done
printf '%s\n' "$build/main.pdf"
```

This leaves the distributed PDF untouched. The last pass should have no unresolved references or overfull boxes. The number of pages and PDF bytes can vary with fonts and package versions.
