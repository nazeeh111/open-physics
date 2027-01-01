# The same two tables can hide different correlations

[Illustrated paper](../../paper/verification.pdf) · [LaTeX](../../paper/verification.tex) · [Complete source and checks](../../paper/arxiv/verification.tar.gz) · [Lean proof](../../lean/Preparation.md) · [Unrestricted theorem](../../README.md)

Two measurements give twelve probabilities. Even if all twelve are exact, can they determine the quantum mutual information? Here are two rank-two states with the same tables. Their quantum mutual informations differ by more than **0.279225257 bit**.

## What changes between the states?

Pick a sign with equal probabilities. For $+$, Bob receives the qutrit $|0\rangle$. For $-$, he receives $(|0\rangle+|1\rangle+|2\rangle)/\sqrt3$. Alice's qubit has Bloch vector $(0.44,y_+,0.75)$ or $(-0.36,y_-,-0.05)$, respectively. Measure in the standard bases, then on a fresh copy in the Hadamard and Fourier bases.

The two settings read Alice's $z$ and $x$ coordinates. Neither sees $y$. Take $u_+=\sqrt{2439}/100$ and $u_-=\sqrt{8679}/100$. Both $y$ coordinates can vary independently between $-u_j$ and $u_j$ without changing a single probability. At the corners both signals are pure.

![Information gap at fixed tables. Each contour joins choices of the two hidden coordinates that leave the same gap. The maxima are at the corners with opposite signs.](signal-levels.svg)

Define the gap $G$ as quantum mutual information minus the sum of both classical mutual informations. The two curves below follow $y_+=t u_+$ and $y_-=\pm t u_-$ for $0\le t\le1$. They start at the same mixed state.

![Gap in bits along two paths. The upper curve ends at about 0.5343 bit with opposite signs, the lower at about 0.2550 bit with matching signs.](fixed-data.svg)

| Hidden coordinates | Joint rank | Quantum mutual information | Gap |
| --- | ---: | ---: | ---: |
| Both zero | 4 | 0.214535915803 | 0.090934303175 |
| Pure, matching signs | 2 | 0.378642431609 | 0.255040818981 |
| Pure, opposite signs | 2 | 0.657867688801 | 0.534266076173 |

Each number in the last two columns is a lower endpoint in bits. Adding $10^{-12}$ gives an upper bound. The first and last rows locate the endpoints of the interval for this preparation. Comparing the last two rows isolates the effect of the relative sign at fixed rank.

## How to check the numbers

Run the commands below from this directory. They require Python 3.10 or newer and the standard library.

~~~sh
python3 -IB two_signals.py
python3 -IB figures.py
~~~

The [first program](two_signals.py) bounds the eigenvalues and logarithms using rational arithmetic. The second checks that the two SVGs reproduce the coordinates in the [LaTeX source](../../paper/verification.tex). The illustrations are explanatory. The accompanying [archive](../../paper/arxiv/verification.tar.gz) also checks the plotted level sets and the two paths.

## Scope of the proofs

* [Lean](../../lean/Preparation.md) proves the entire interval in this preparation model, the ordering by signs and the optimal pure-signal coefficient. For this example it checks positivity, trace, both ranks, the four bases, all probabilities and a strict enclosure for the difference of the two gaps.
* [Section 6](../../paper/verification.pdf) proves a separate sharp bound on paper. Two thirds of the Holevo information of Alice's two signals lies between the measured sum and the quantum mutual information. The table of individual values above uses an independent rational calculation.
* [The purity theorem](../../lean/Selection.md) and [the unrestricted preprint](../../paper/cover.pdf) allow arbitrary joint states. Neither assumes this two-signal preparation.
