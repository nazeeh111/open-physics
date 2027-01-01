# Coherent information of stabilizer projectors under qubit depolarization

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · Open Physics · Research draft, 1 January 2027

The input is the **maximally mixed state on a stabilizer code**. The channel independently depolarizes each qubit, multiplying its Bloch vector by $t$. The total probability of a nonidentity Pauli error is $3(1-t)/4$.

At $t=10127/15000$, or total error probability $4873/20000$, the manuscript excludes positive coherent information for the following inputs at **every block length**.

| Family | Sufficient range | Where to look |
|---|---|---|
| Every site with two independent local check directions belongs to a weight-two check. Other checks are unrestricted. | $0\le t\le 351/500$ | Theorem 1 |
| One CSS check space has a basis of disjoint supports, of arbitrary sizes. The other space can couple the blocks subject to CSS orthogonality. The theorem also permits even-weight blocks. | $0\le t\le169/250$ | Theorem 2 |
| Both CSS families can overlap, provided the binary weight criterion holds. The paper gives a 192-site example. | $0\le t\le169/250$ | Proposition 8 |

CSS means Calderbank–Shor–Steane. The conclusions concern the normalized code projector. The general stabilizer case and the unassisted capacity optimized over all inputs remain open here.

## Why the proofs differ

For weight-two checks, the code contains repetition blocks of two or three sites after local changes of Pauli axes. A comparison valid for arbitrary input distributions reduces each block to a random exact observation. Complementary observations have a fixed total rank.

For disjoint CSS checks, one block hides a common binary flip. Before any exact bit is known, that flip has posterior bias either zero or at least $t$ in magnitude. After one exact bit is known, all uncertainty about the flip given the block message disappears. These two stages give different information bounds.

Proposition 9 checks a potential shortcut. For a four-site linear message, replacing one classical channel by its dual decreases the information by approximately **0.000596055398 bits**. This rules out monotonicity in arbitrary replacement order. The endpoint comparison remains open. The example itself satisfies Theorem 2.

## Reproduce the calculations

Use Python 3.10 or newer from this directory. The scripts require only the standard library. They do not use the network or write output files.

~~~sh
python3 -I -B verify_bounds.py
python3 -I -B test_codes.py
python3 -I -B test_fisher.py
~~~

| File | What it checks |
|---|---|
| [verify_bounds.py](verify_bounds.py) | Rational inequalities in the proofs, including the entropy-series tails, the two reveal counts, the repetition table and a rigorous enclosure of the four-site difference. |
| [test_codes.py](test_codes.py) | Physical quotient probabilities by integer convolution, noiseless and completely mixed controls, representative stabilizer and CSS codes, the 192-site weight test, 120 block priors and direct enumeration of the four-site experiment. Entropy values in this script use floating point. |
| [test_fisher.py](test_fisher.py) | Direct enumeration of both repetition channels and 660 rational matrix comparisons, covering every positive four-symbol prior of denominator twelve at two multipliers. |

The finite tests exercise the calculations. The proofs for arbitrary lengths and priors are in the manuscript.

## Rebuild the PDF

Use pdfLaTeX with AMS classes, Latin Modern, geometry, booktabs, microtype, TikZ, hyperref and bookmark. A separate build directory keeps intermediate files out of the source directory.

~~~sh
build_dir="$(mktemp -d)"
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -file-line-error \
    -interaction=nonstopmode -output-directory="$build_dir" main.tex || exit 1
done
printf '%s\n' "$build_dir/main.pdf"
~~~

The included PDF was compiled with pdfTeX from TeX Live 2026. Other TeX installations can produce different PDF bytes.

## Primary sources

The manuscript uses the [additive description of stabilizer codes](https://arxiv.org/abs/quant-ph/9608006), the CSS constructions of [Calderbank and Shor](https://arxiv.org/abs/quant-ph/9512032) and [Steane](https://arxiv.org/abs/quant-ph/9601029), and the [coset and repetition-code analysis of DiVincenzo, Shor and Smolin](https://arxiv.org/abs/quant-ph/9706061). The complementary linear observation comes from [Yan and Gan, section 14](https://hexagonmath.org/pdf/2612.06437v1). The four-site comparison uses [Renes's channel duality](https://arxiv.org/abs/1701.05583). The connection to unassisted capacity uses [Devetak's coding theorem](https://arxiv.org/abs/quant-ph/0304127).
