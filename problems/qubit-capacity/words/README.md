# What can two product words tell us about a Pauli channel?

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Numerical checks](numerical.py)

A single fair bit selects one of two length-3000 strings. One string repeats the positive eigenstate of Pauli $X$ and the other repeats its negative eigenstate. For the Pauli probabilities

$$
(p_I,p_X,p_Y,p_Z)=(3149,1,1,2849)/6000
$$

the receiver learns more about the bit than the environment. The difference is about **0.000543 nats of coherent information for the block**. The proof certifies its strict sign.

For the same channel, **no pair of product words at any length reverses the power-overlap comparison**. This includes the two words above. In the [unrestricted theorem](../paper/powers.tex), at least one of the two words witnessing a reversal must therefore be entangled across channel uses.

## What the tests decide

A product word is a tensor product of pure one-qubit states. The letters at different positions can differ. The receiver and environment states of a word $x$ are denoted by $B_x$ and $E_x$.

| Question | Result in the paper |
| --- | --- |
| Does $\operatorname{Tr} B_x^s B_y^{1-s} \ge \operatorname{Tr} E_x^s E_y^{1-s}$ hold for every product pair and every $0<s<1$? | Theorem 1.1 gives six necessary and sufficient inequalities at Choi rank at least three. Any failure has a one-use witness at $s=1/2$. Section 1 covers lower ranks. |
| What if the trace of each product of square roots is replaced by its trace norm? | Theorem 3.1 reduces this root fidelity comparison to the two largest squared Bloch multipliers. |
| Can two repeated words transmit even when all the product power comparisons hold? | Theorem 1.2 proves a whole family of examples, including the one above. |
| Can an arbitrary distribution on a fixed product of local orthonormal bases help? | Theorem 5.1 gives a sufficient test excluding a coherent information gain, with a comparison that permits quantum side information. |

For the last question, the local bases can be chosen independently at the different sites. The input probabilities can be correlated. The laws $(5,1,0,1)/7$ and $(13,1,1,2)/17$ have positive quantum capacity even though every such diagonal input gives nonpositive coherent information. The same diagonal bound applies to $(13,1,0,6)/20$ and $(14,1,1,3)/19$. The unrestricted capacity signs of these last two channels remain undecided here.

## Near complete dephasing

In the paper $q=p_X+p_Y$ is the bit-flip probability. With $b=\sqrt{Kq}$, the family is

$$
p=\tfrac12(1-q+b,\ q+c,\ q-c,\ 1-q-b),\qquad |c|\le q.
$$

For each fixed $K>0$ and all sufficiently small positive $q$, product power comparisons reverse exactly when $K\ge8$. Root fidelity reverses exactly when $K\ge4$. The diagonal-input bound applies for $K<8\ln 2$. These statements concern different tests. At $K=7.5$, $0<q\le1/2000$, the repeated pair succeeds at length $\lceil1/q\rceil$. When $c=0$, the [companion lower bound](../paper/dephasing.tex) shows that the order $1/q$ is necessary even with arbitrary inputs.

The [companion study](../paper/capacity.pdf) gives the unrestricted overlap theorem, an earlier inverse-length construction and a [sharp coefficient for classical inputs under depolarization](../paper/classical.tex). Neither the diagonal bound nor the product comparison settles whether any qubit channel outside antidegradability has zero capacity.

## Reproduce the checks

From this directory, use Python 3.11 or newer with assertions enabled. The exact checks require only the standard library. The numerical checks additionally require NumPy. The commands below use the reference installation of Python 3.13 with NumPy 2.5.2. If your Python installation has a different executable name, substitute it in both commands.

```sh
python3.13 -B exact.py
python3.13 -B numerical.py
```

The first script checks polynomial identities by exact interpolation, rational estimates in the repetition proof and four examples from the diagonal bound. It also checks a law where all six power inequalities fail. Look for `All exact checks passed.`

The second script checks 17,920 pairs on 896 laws, 600 root fidelity calculations, nine repetition experiments and conditional entropies with noncommuting side states. It also tests two-site inputs with correlated labels. For the example above, find the row with $n=3000$ and $c/q=0$.

| $H(L\mid B)$ | $H(L\mid E)$ | Coherent information |
| ---: | ---: | ---: |
| 0.008630929 | 0.009173730 | 0.000542801 |

These are floating-point values in nats. The final line should read `All numerical checks passed.` The all-length claims rely on the proofs.

## Build the paper

The self-contained source uses pdfLaTeX, AMS classes, Latin Modern, geometry, booktabs, microtype, TikZ, hyperref and bookmark. The bibliography is included in the source. From this directory run

```sh
pdflatex -halt-on-error -no-shell-escape main.tex
pdflatex -halt-on-error -no-shell-escape main.tex
pdflatex -halt-on-error -no-shell-escape main.tex
```

The reference build used TeX Live 2026 with `SOURCE_DATE_EPOCH=1798761600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`.

Open Physics · Research draft · 1 January 2027
