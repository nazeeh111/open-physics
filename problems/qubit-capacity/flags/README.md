# How much flagged erasure stops quantum transmission?

[Read the 18-page paper](thresholds.pdf) · [Single-file LaTeX source](thresholds.tex) · [Exact calculations](../checks/README.md) · [Lean coverage](../lean/README.md) · [Main qubit problem](../README.md)

A receiver either gets a depolarized quantum state or sees a separate symbol for a loss. How much loss makes communication impossible even with a helper whose own output the environment could reproduce?

**Two different probabilities answer two different questions.** For a qubit whose Bloch vector shrinks to four fifths of its length, the first cutoff is $13/48$. Starting there, even with any antidegradable helper, both private and quantum capacity vanish. Only at $2/7$ does the environment become able to reproduce the receiver's output.

![At four fifths Bloch multiplier, 13 over 48 stops transmission with any antidegradable helper. Two equal receivers become possible at 2 over 7.](erasure.png)

## Read the thresholds

Here $q$ is the total probability of applying a nonidentity Pauli, each of the three errors equally likely. The second noise parameter $e$ is the probability of erasing that result and raising the flag. The endpoints in the table belong to the zero-capacity and antidegradable regions, respectively.

| $q$ before erasure | Bloch multiplier $t=1-4q/3$ | First $e$ with zero capacity for every antidegradable helper | First $e$ with two equal receivers |
|---|---|---|---|
| $3/20$ | $4/5$ | $13/48$ | $2/7$ |
| $4873/20000$ | $10127/15000$ | $2238629/102556129$ | $127/5127$ |
| $1/4$ | $2/3$ | $0$ | $0$ |

Below the first threshold, half-amplitude damping suffices as a helper. Six damping inputs give a quadratic witness. The number of channel uses needed to transmit reliably can be much larger.

The loss symbol occupies a third output level. This is a qubit-to-qutrit example. At $q=4873/20000$ and **no** erasure, positive joint capacity with half damping is proved. The [unassisted solo question](../README.md) remains open.

## One comparison for several measures

For a random choice of nonnegative Bloch multiplier $t_i$ with probability $p_i$, allow the receiver to see the index $i$. Positive quantum capacity with some antidegradable helper is equivalent to

$$
\sum_i p_i\frac{6t_i^2}{2+t_i}>1.
$$

The paper gives a one-variable minimization for general dimensions in Theorem 2. Theorem 6 shows that the same sharp coefficient governs conditional mutual information, relative entropy and fractional overlaps for arbitrary finite channels. Section 6 gives the erasure cutoff for **unequal Pauli error probabilities**. For dephasing followed by erasure, a direct input also settles the unassisted sign.

## Check a claim

From the repository root with standard Python 3.11 or newer, run

```sh
python3 -I -B problems/qubit-capacity/checks/mixture.py
python3 -I -B problems/qubit-capacity/checks/flagged.py
python3 -I -B problems/qubit-capacity/checks/reverse_flags.py
python3 -I -B problems/qubit-capacity/checks/pauli_flags.py
```

The first script tests an example in dimension three where checking both endpoints misses a strict inequality in the interior. The last script compares the unequal-error formula with the depolarizing calculation and checks 267 rational amplitude tuples.

The [Lean library](../lean/README.md) verifies specified scalar steps, including the piecewise optimum and the interior sign. The general operator arguments, the coding implications and the full paper have not been formalized together.

## Rebuild the paper

From this directory run `pdflatex -no-shell-escape -halt-on-error thresholds.tex` three times with TeX Live and the standard AMS, Latin Modern, TikZ, geometry, microtype, booktabs, hyperref and bookmark packages. No separate bibliography or figure files are required. To rebuild the chart in the guide, compile [erasure.tex](erasure.tex) and run `pdftoppm -png -r 260 -singlefile erasure.pdf erasure`. The figure in the paper uses the same equations. The reference build used TeX Live 2026, `SOURCE_DATE_EPOCH=1798761600`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`.

[Back to the main study](../README.md) · [Sources and prior results](../PRIOR.md)
