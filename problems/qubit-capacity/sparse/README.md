# Ordered moments for sparse and locally prepared qubit states

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Rational checks](exact.py) · [Matrix checks](numerical.py)

**Open Physics · Research draft · 1 January 2027**

For a unit vector $u$, write $F$ for independent qubit depolarization with Bloch multiplier $t$. A matrix $X$ can describe a transition from one output letter to another. Its two ordered costs weight the initial and final letters differently. The question is whether one can put a fixed positive weight $r$ on the reverse cost at every block length, for all complex matrices.

$$
\|F(X)u\|^2\le
\langle u,F(X^*X)u\rangle^{1-r}
\langle u,F(XX^*)u\rangle^r .
$$

**For a fixed number of basis strings, the threshold is sharp.** For each fixed support bound $m\ge2$, a uniform positive exponent exists exactly when $2t^2/(1+t)<\sqrt{1-t^2}$. At and above the crossing, $t=0.757442324\ldots$, equal superpositions of the two constant words violate every proposed positive exponent at long enough lengths. The crossing coincides with the limiting repetition-code noise in [Fern and Whaley, Table III](https://arxiv.org/pdf/0708.1597). The theorem here concerns the ordered costs for all observables.

## What is covered at the proposed noise?

At $t=10127/15000$, corresponding to total nonidentity Pauli error probability $4873/20000$, the following bounds hold.

| Input restriction | Guaranteed exponent | Location |
| --- | --- | --- |
| Any two basis strings, arbitrary amplitudes | $1/16$ | Theorem 2, Section 4 |
| At most $2^{n/32}$ words, pairwise distance at least $n/4$, $n\ge2048$ | $1/20$ | Theorem 2, Section 3 |
| At most one excitation, including a possible vacuum amplitude | $1/25000$ | Theorem 3, Section 6 |
| Any fixed bound on the number of words | A finite recursion in the support bound | Section 3 |
| Any fixed bound on the number of excitations | Explicit, depending on the bound | Section 6.5 |
| A circuit with bounded depth and gate arity on a product state | Explicit, depending on the circuit bounds | Section 5 |

The last two families admit positive exponents for **every** fixed $0<t<1$. A product basis is a tensor product of local orthonormal bases. Word support counts occupied strings. An excitation budget limits the number of ones per occupied string. A single excitation may be coherently spread over arbitrarily many positions.

The positive results prove the stronger bound in equation (2) of the paper. It permits arbitrary products of allowed input blocks at a common exponent, even when the observable acts on all blocks jointly. Convex mixtures are allowed as well.

**The unrestricted exponent and the unassisted capacity at the proposed noise remain undecided by these results.** The support, excitation and circuit bounds cannot simply be removed. For context see the papers on [tilted moments](../marks/main.pdf) and [entanglement across random cuts](../entanglement/main.pdf).

## An explicit choice for every fixed support bound

For $m\ge2$ at $t=10127/15000$, the recursion in the proof of Theorem 1 can use

$$
L(k)=64+32k+8\lceil\log_2 m\rceil,\qquad
K=\frac{(64+8\lceil\log_2 m\rceil)(33^{m-1}-1)}{32}.
$$

Then $r=b^K/(4K)$ suffices, where $b=(1-t)/2$. This conservative choice becomes very small. The two-word calculation in Section 4 gives a much larger weight for $m=2$.

To verify the cutoff, start at $r_0=1/20$ in equation (7). The denominator obeys $1-\max(\kappa_k,\omega_{r_0})\ge(1-\omega_{r_0})b^k$, since $1-\kappa_k\ge b^k/2$ and $\omega_{r_0}>1/2$. Also $1/(b\sqrt{1-t})<11$. Thus $f_k(d)\le32\sqrt{d+1}(9/10)^d 11^k$. At $d=64$ the expression with $k=0$ is below one. Increasing the distance by 32 pays for a factor 11, and increasing it by 8 pays for a factor 2, including the change in the square root. The expression decreases for $d\ge64$. This pays for all the other words in the row sum. Iterating $k\mapsto k+L(k)$ from zero for $m-1$ steps gives $K$. Finally $\log(1/b)<2$ and $\sqrt{1-b^k}\le \exp(-b^k/2)$ give the second condition of equation (6) for $k\le K$.

## Reproduce the checks

Run with Python 3.11 or later and assertions enabled. The first command uses only the standard library. The second also needs NumPy.

```sh
python3 -B exact.py
python3 -B numerical.py
```

- `exact.py` brackets the crossing by rational comparisons. It checks the bounds for the separated supports, all finite cases and tail ratios used for two words, and the one-excitation exponent. It verifies the arithmetic test for equal two-word superpositions on opposite sides of the crossing at length 32. Its final line is `The two opposite GHZ controls passed.`
- `numerical.py` uses seeded complex matrices on up to four qubits. It checks the complete positivity and reconstruction of the circuit factorization, including overlapping supports and an output discard. Excessive input noise must fail the positivity check on an entangling circuit. It also compares the dual scores with the two-word formulas, checks the order-sensitive mean correction in the separation proof, checks a joint observable across two allowed blocks, and tests the excitation model, gap, negative moment and interpolation estimates. A noncommuting one-qubit control distinguishes the unphased trace pairing (about 0.99994333) from the squared norm at the strip midpoint (one). The test also checks boundary phases and the uniform estimate from the weight blocks. Its final line is `Excitation matrix model, gap, negative moment and strip estimates passed.`

The matrix checks cover finite examples. The all-length estimates and the equality case at the threshold are proved in the paper.

## Rebuild the PDF

Use a recent TeX Live installation with pdfLaTeX, AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. Run from this directory.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -no-shell-escape -output-directory=build main.tex || exit 1
done
```

The resulting paper is `build/main.pdf`. Check the final log for missing references and layout warnings.
