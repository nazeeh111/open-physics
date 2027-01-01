# Transmission error and entanglement across random cuts

Open Physics · Research draft · 1 January 2027

[Paper](main.pdf) · [LaTeX source](main.tex) · [Parameter checks](check.py) · [Complex matrix tests](numerical.py)

How much entanglement is needed inside **one encoded letter** to send a qubit reliably? Suppose each channel independently has a fixed probability of replacing its input by a state that carries no information about the input. The paper gives an error bound that is uniform in the number of uses. It allows arbitrary unassisted encoders and decoders, including mixed encodings.

Choose a subset of the physical qubits by independently keeping each with probability one half. Write $F(y)$ for the average entropy in nats of the reduced state of a pure vector $y$ on that subset. It measures entanglement across a random cut. For mixed states the theorem allows averaging over **any** pure-state decomposition, so classical mixing alone need not raise the estimate.

For the depolarizing channel at total Pauli error probability **4873/20000**, take $C=4+30\log 5$. If a single pure logical letter is encoded as the ensemble $(p_i,y_i)$, the squared Bell overlap satisfies

$$
1-F_{\mathrm{Bell}} \ge
\frac{\exp\!\big(-25C\sum_i p_iF(y_i)\big)}{40\cdot 2^{25}} .
$$

The constants are sufficient. The results leave open whether unassisted quantum capacity is positive at this noise level.

## Consequences and proof

| Result | Necessary condition or estimate |
| --- | --- |
| Theorem 1 | Exponentially small transmission error requires mean cut entropy proportional to block length for every encoded pure logical letter and every ensemble representing it. |
| Propositions 2 and 3 | For a unit vector $y$ and any complex matrix $W$ satisfying $W^*W+WW^*\preceq I$, the deficit $1-\lVert P_t^{\otimes n}(W)y\rVert^2$ has a positive lower bound in terms of $F(y)$. This includes square-zero contractions. |
| Corollary 9 | Even a fixed positive squared overlap with a pure state of border tensor rank $r$ gives an inverse polynomial lower bound on the deficit in terms of $r$. |
| Theorem 10 | A single test controls mass near a separated family of product states. It applies to coherent superpositions and permits different local bases at different centers. |
| Theorem 11 | With error at most $e^{-cn}$, approximating an encoded letter at fixed positive fidelity requires depth at least $\tfrac12\log_k n-O(1)$ for gates on at most $k$ wires. Exponentially accurate preparation requires $\log_k n-O(1)$. Extra discarded wires are allowed. |

The proof tests only the randomly replaced sites, then extends a bounded polynomial to a test on the entire input. A separate entropy argument chooses measurement bases adaptively and combines conditional states from the two sides of a cut. The circuit bounds use independent marks on the physical sites and a polynomial in commuting projectors. No reverse hypercontractivity assertion is required.

## Reproduce the checks

Run in this directory. The first script uses the standard library. The second was tested with Python 3.13 and NumPy 2.5.2.

```sh
python3 -I -B check.py
python3.13 -B numerical.py
```

The parameter inequalities and a finite example of the circuit selection probabilities are checked with exact fractions. The first script also enumerates the two entropy curves through 16 qubits and evaluates samples of the Chebyshev polynomial in floating point.

The matrix tests compare explicit replacement subsets with the polynomial formula on 50 complex examples through five qubits. They also test two packing parameter choices, arbitrary mixed encoders and decoders, the adaptive entropy proof on random and structured inputs, and the circuit construction with discarded wires. These finite checks complement the proofs in the article.

## Rebuild the PDF

Use pdfLaTeX with the AMS classes, Latin Modern, geometry, booktabs, microtype, TikZ, hyperref and bookmark. All figures are drawn in the source. Build in a fresh directory from a POSIX shell.

```sh
build=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory="$build" main.tex || exit 1
done
printf '%s\n' "$build/main.pdf"
```

The bundled PDF was built with TeX Live 2026. Other releases and fonts can change the output bytes.
