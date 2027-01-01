# The Pauli degree of reliable quantum decoding

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Matrix tests](numerical.py)

**Open Physics · Research draft · 1 January 2027**

Suppose a decoder can recover one qubit with very small Bell error. Can the receiver approximate even one logical measurement by adding many terms, each acting on just a few physical qubits?

**Exponential reliability forces linear degree.** Under independent depolarizing noise, if the Bell error is exponentially small in the block length, every sublinear degree captures exponentially little of the decoded measurement. The statement applies to arbitrary encoders and decoders. Different terms may overlap and together touch every site.

The Pauli degree of an observable is the largest number of nonidentity factors in any Pauli word that occurs in it. The approximation uses the average state $\overline B$ at the receiver before decoding. Its squared error is $\operatorname{Tr}\overline B(X-Y)^*(X-Y)$ for the decoded measurement $X$ and its approximation $Y$. Even complex approximants with unbounded coefficients are allowed.

## How strong is the requirement?

For a logical qubit at total Pauli error probability $4873/20000$, the paper gives the following necessary degrees.

| Target Bell error | One axis within receiver norm $1/2$ | Two perpendicular axes represented exactly |
| --- | ---: | ---: |
| $10^{-3}$ | 3 | 5 |
| $10^{-6}$ | 5 | 9 |
| $10^{-12}$ | 10 | 17 |
| $10^{-24}$ | 20 | 34 |

These are conditional requirements on a successful decoder. **Whether this channel has positive unassisted quantum capacity remains open.**

## What the paper proves

- **Theorem 1** bounds the weighted orthogonal projection of the adjoint decoder image of every traceless logical unitary, in every message dimension. The norm of that projection is at most $(1+K^{d/2})\sqrt{\epsilon}$ at degree $d$ and Bell error $\epsilon$. Here $K=17.82911678\ldots$ at the proposed noise. Section 3 gives the corresponding depth restriction for circuits with bounded gate inputs.
- **Theorem 2** compares the two orders of a second moment with sharp factor $R^d$, where $R=(1+t)/(1-t)$ and $t$ is the Bloch multiplier. A separate positive moment controls approximation. An explicit two-qubit input at $t=4/5$ shows why the sharp factor for reversing the order cannot generally handle projection.
- **Propositions 3 and 4** bound the Bell score by $2.648^d/m$ at the proposed noise if the *whole* decoder has degree at most $d$, and give an exact degree-one exponent for the tilted moment test. Here $m$ is the message dimension.
- **Theorem 6** gives a separate zero-capacity criterion. For Hermitian observables of degree at most $d$, compare the logarithmic commutator with the squared changes under local Pauli conjugations. The best constant grows at most linearly in $d$ at zero capacity and at least exponentially at positive capacity. **Proposition 7** gives the sharp degree-independent bound for fully separable inputs, including complex observables.

The [one-excitation result](../marks/README.md) restricts the encoder and allows arbitrary decoding. The [degree-four calculation](../paper/degree-finite.tex) excludes strict violations of a quadratic test through degree four. Failure of its certificate at degree five supplies no violating observable. The present projection bounds apply at all degrees with a degree-dependent cost.

## Reproduce the checks

Run from this directory with Python 3.11 or later. The first command uses the standard library. The second also uses NumPy.

```sh
python3 -B exact.py
python3 -B numerical.py
```

The exact checks multiply Pauli labels with phases, verify the local moment blocks and eigenvalue formulas at seven rational multipliers, and require a missing transpose to change the result. They check both adjacent integer degrees at every point of Figure 1, enclose the logarithms in Table 1 by rational series bounds, and verify the two-qubit counterexample and the majority energy at odd lengths through seven. Expect `All exact identities, thresholds and negative controls passed.`

The matrix tests use 45 input purifications on one to three qubits, including entangled states and mixed states. They compare the weighted projections with a singular-value computation, check the two local spectra and the lifted adjoint moment, and evaluate the energy by summing physical Pauli conjugations. An additional 38 complete codes test the decoder bounds by direct Bell scores. These include seeded random channels and codes that retain a fixed set of wires. The numerical checks use floating-point tolerances and do not prove the statements at arbitrary length.

## Rebuild the paper

Use a recent TeX Live installation with pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
cmp main.pdf build/main.pdf
```

The comparison checks byte equality. Different TeX or font versions can change the resulting bytes. The supplied PDF was built with pdfTeX 1.40.29 and matched a second build in an empty directory.
