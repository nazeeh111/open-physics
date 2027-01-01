# Symmetric extensions in a quadratic test for depolarizing channels

Open Physics · Research draft · 1 January 2027

[Paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](check.py) · [Matrix and channel tests](vectors.py)

The quadratic criterion for zero quantum capacity tests a receiver observable and an input vector chosen independently. A stronger test allows correlations between these arguments, subject to symmetric extensions and positive partial transpose (PPT) across every cut. Each extension lives in the tensor product of the two symmetric subspaces.

**Above the cloning threshold, even exponentially many copies of the two arguments can leave this stronger test negative.** At or below the threshold the first level works for every block length. The negative marginals in this paper need not come from a physical pair of arguments. The unassisted capacity at total Pauli error 0.24365 remains open.

## What the orders count

Write `n` for the number of noisy qubits. The two orders `k,l` count copies of the observable coefficient space and of the input space. They are separate from `n`. At `t = 10127/15000` the following bounds hold for all sufficiently large `n`. The rates use natural logarithms and have been rounded down.

| Version of the stronger test | A sufficient condition for failure |
| --- | --- |
| Full observable space, any invertible local coordinates | `log(l)/n ≤ 0.5536880` for any finite `k` |
| Traceless observables, any invertible local coordinates | `log(kl)/n ≤ 0.5536880` |
| Traceless, Pauli words rescaled by the inverse channel multiplier for each nonidentity letter | `log(max(k,l))/n ≤ 0.2862526` |
| Traceless, ordinary Pauli words | `log(max(k,l))/n ≤ 0.3065714` |

Theorem 1 gives the full unequal-order bounds. It allows the coordinate changes to depend on the length. Equation (6) explains the implication for sums of squares multiplied by powers of arbitrary positive definite local quadratic forms. These bounds do not establish which larger orders would suffice.

Theorem 2 restricts the observables. At Pauli degree six, where every term touches at most six sites, even all fixed pairs of orders fail eventually. Degree four admits the first-level certificate at every length. Appendix B gives an explicit upper bound of `10^16` qubits for the first-level obstruction at degree five. This bound follows from a finite polynomial inequality and an averaging estimate. It requires no matrix of that size.

## How the argument works

1. Start with a negative PPT test for a shorter block, as in the [original partial-transpose obstruction](../paper/obstruction.tex) and the [two-disk proof](../squares/README.md).
2. Add one empty symbol to each space. A local map embeds any PPT starting state into a fully PPT symmetric extension. A specified noisy version of the starting state occupies a small part of its marginal.
3. Encode the labels of these parts using the added noisy qubits. The labels make unwanted contributions smaller than the negative term. Three classical words suffice even when the two spaces are given arbitrary positive definite metrics.

The [symmetric extension hierarchy](https://doi.org/10.1103/PhysRevA.69.022308) and [fixed-dimension approximation bounds](https://arxiv.org/abs/2612.25029v1) concern separability. Here the witness is fixed by the depolarizing channel. The proof also distinguishes extensions of the two arguments from extensions of the physical receiver or constrained tests of encoders and decoders.

The [dimension-exponent criterion](../paper/dimension.tex) reformulates zero capacity at this parameter as a bound by a fixed positive power of the partial trace norm for every output effect. The extension obstruction concerns a proposed proof of the quadratic criterion. It gives neither that power bound nor an effect violating it.

## Reproduce the checks

From this directory run

```sh
python3 -I -B check.py
python3.13 -B vectors.py
```

The first script needs only Python 3.10 or later. Rational interval estimates certify the displayed rates. Exact arithmetic verifies the two-disk inequalities, the degree-four certificate, the degree-five polynomial with its finite-length error, and finite binomial moment identities.

The second script needs NumPy. It tests the interpolation formula through order 99 and all 42 subset transposes for six small local maps. It also checks correlated binary laws, Hamming flag moments and metric balancing on dense complex matrices. The final channel test evaluates the mapped quadratic form using actual depolarizing probabilities. Its one-qubit example is positive at the target. It becomes negative at `t = 0.82`, and sufficiently long labels preserve both signs. These finite examples check the construction. They supply no all-length capacity conclusion.

## Rebuild the PDF

The file includes both TikZ figures and its bibliography. Use pdfLaTeX with AMS classes, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark.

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

The reference build used TeX Live 2026. Font and package versions can change the PDF bytes.
