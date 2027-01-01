# Tilted moments and sparse encodings for Bell transmission

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Numerical checks](numerical.py)

**Open Physics · Research draft · 1 January 2027**

How well can a sender preserve entanglement of dimension `d` when there is no limit on the number of uses of a noisy channel? The Bell score is the probability of passing a projection onto the intended maximally entangled state after decoding.

Theorem 1 compares two exponents. The first, ξ, measures how fast the best Bell score falls with the message dimension. The second, σ, measures the strongest inequality between the squared transition amplitude and two second moments of a complex observable, with opposite product orders. Both tests range over every finite block length. They obey

$$
\frac{\sigma}{1+\sigma}\leq \xi\leq\sigma.
$$

In particular the two exponents vanish together. Under the positive symmetric-side-channel-assisted capacity hypothesis of Yan and Gan, vanishing is equivalent to positive unassisted quantum capacity. At total Pauli error probability `4873/20000`, the angular calculation gives an upper bound of `0.231249261134` on both exponents. **The unassisted capacity sign at this noise remains open.**

## Which codes are covered?

A blank is a fixed pure letter used in every position except those carrying excitations. A one-excitation encoder may put the position of the change into a quantum superposition.

| Result | What varies | What is fixed |
| --- | --- | --- |
| Theorem 1 and Proposition 3 | The letter itself may occupy a growing channel block | A chosen transition while taking the position limit |
| Theorem 2 | Message dimension, length, isometric encoder and decoder | One channel and one blank with invertible output, at most one excitation |
| Proposition 5 | Preparation, decoder and length | Excitation budget or tail relative to a product basis |
| Theorem 6 | Number of positions per group and the decoder | Message dimension and the uniform grouped qubit encoder |

For qubit depolarization with Bloch multiplier `10127/15000`, Theorem 2 gives a leading one-excitation score of `2.806105178… / d`. Its finite upper bound differs from the score of a decoder on just `d` qubits by an exponentially small quantity. Theorem 6 gives a different limit. It fixes the dimension and finds the first correction as the group size grows. That correction comes from choosing the most likely group when all collective lowering operators vanish.

## Reproduce the checks

Run from this directory with Python 3.11 or later and assertions enabled. The first command uses the standard library. The second also requires NumPy.

```sh
python3 -B exact.py
python3 -B numerical.py
```

- `exact.py` checks the scalar score identity, the qubit partial-transpose block and a smaller coefficient that fails, trace weights, the explicit decoder sums and the central spin allocation. Integer square roots, alternating arctangent bounds and rational arithmetic enclose the angle in equation (8) and all printed entries of the final table. The spin calculation rounds down each single-group mass and adds a bound for the total discarded mass. It also compares that enclosure with direct tuple sums at sizes 2, 8 and 16. At size 16,384 only the gain from a better decision in the vacuum sector is evaluated. Expect the final line `All finite identities, negative controls and table enclosures passed.`
- `numerical.py` compares 20 direct channel calculations on at most six qubits with finite spin sums for a prescribed decoder. The inverse square root is taken on its support, followed by a uniform guess on the kernel. For 30 marked words it compares the position expansion at two paired positions with the physical tensor matrices, then compares the limiting pairings with independent occupation sums. It checks 12 weighted Schmidt identities and the operator inequalities behind Theorem 2 on 40 seeded complex channel and code samples. A reversed product without the required correction must fail the matrix comparison. The direct scores must agree with their enclosures to within `1e-12`.

These checks test finite instances and arithmetic. The all-length statements, passage to the limiting moments and asymptotic optimality are mathematical arguments in the paper. Neither script optimizes arbitrary codes at the proposed noise.

## Rebuild the paper

Use a recent TeX Live installation with pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. This builds into a separate directory. The first pass in an empty directory creates the cross-references.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -no-shell-escape -output-directory=build main.tex || exit 1
done
```

The finished paper is `build/main.pdf`. Check the final log for missing references and layout warnings.

## Sources and scope

- [Yan and Gan, Theorem 2.1](https://hexagonmath.org/pdf/2612.06437v1) connects the dimension exponent to quantum capacity under the assisted-capacity hypothesis. Their exponent allows arbitrary block length at fixed dimension.
- The [companion paper](../paper/capacity.pdf) uses the arbitrary-preparation convention. [Theorem 7.1](../paper/dimension.tex) relates the exponent to partial traces and conditional Rényi entropy. [Theorem 2.1](../paper/partner.tex) and Corollary 7.3 give the assisted hypothesis for non-antidegradable qubit channels.
- [Osman](https://doi.org/10.5281/zenodo.25725724), Sections 5–6 and 11–12, gives the asymmetric test, coherent marks, Gaussian transfer and angular inequality. The numerical application in Section 3 uses the last two steps with the one-qubit letter. The [separate audit](../PRIOR.md) describes the scope of the computer-assisted threshold calculation.
- [Goel, version 1.04, Section 2](https://doi.org/10.5281/zenodo.25162753) is the collective-mode reference used by Osman. The [later version](https://doi.org/10.5281/zenodo.25567425) develops the quadratic capacity criterion.

The exponent comparison and the sparse code bounds are proved directly here. The two external applications in Section 3 specify where the capacity and Gaussian-transfer results enter.
