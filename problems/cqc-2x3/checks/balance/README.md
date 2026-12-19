# Checks for *Complementary correlations near one uniform qutrit readout*

[Article](../../paper/balance.pdf) · [LaTeX](../../paper/balance.tex) · [Source archive](../../paper/arxiv/balance.tar.gz) · [Input hashes](inputs.sha256) · [Lean 4](../../lean/Uniform.md)

These tests concern sufficient conditions for the qubit–qutrit conjecture. A failure of a condition leaves the sign undecided.

From `problems/cqc-2x3` use Python 3.10 or later and its standard library.

~~~sh
python3 -I -B checks/balance/verify.py --replay --compare
python3 -I -B checks/balance/controls.py
~~~

The first command checks the exact archive membership, SHA-256 digests and source bytes, runs the two scripts extracted to a temporary directory with assertions disabled and compiles the extracted source three times. The byte comparison requires the same TeX installation. Use `--replay --build` to check a different installation or `--replay` alone without TeX. From the archive alone run `python3 -I -B anc/bounds.py` and `python3 -I -B anc/examples.py`.

- [bounds.py](bounds.py) checks the moment and variance comparisons with rational enclosures, the two cases of the perturbation and the path identity. It verifies the strict margins used on both sides of the split at $17/25$.
- [examples.py](examples.py) uses exact arithmetic in $\mathbb Q(\omega)$, with $\omega^2+\omega+1=0$. It verifies the projections, overlaps, positivity, traces, ranks, marginals and all four measurement tables of each example in Section 6. Its entropy calculation uses 1,600 terms, with outward bounds on the tail after removing all exact zero modes. The first two examples have a single readout at the boundary of (3). The last uses the variance comparison (1).
- [controls.py](controls.py) checks a pure state and a padded fair bit. It also checks rejection of a negative eigenvalue, wrong rank or trace, incorrect dimensions, an enlarged perturbation and a changed source.

| Joint rank | Qutrit perturbation $\epsilon$ | Open interval for the gap in bits |
| --- | --- | --- |
| 6 | $1/10^6$ | $(0.0010247540,\ 0.0010247541)$ |
| 4 | $1/10^6$ | $(0.0060833645,\ 0.0060833646)$ |
| 4 | $1/40$ | $(0.0055910646,\ 0.0055910647)$ |

All intervals are positive. These examples illustrate the tests. The proofs in Sections 2–5 address every state meeting either condition.

## Prior inputs

The paper uses the [curvature and binary label estimates](../../paper/marginal.tex) in Section 2, the [Jordan moment bound](../../paper/exclusion.tex) in (15) and the [two uniform-law inequalities and large-outcome result](../../paper/complementary.tex) in Section 5. Use the commands below to replay the earlier certificates. Run the last script with its local import of `fair.py` available.

~~~sh
python3 -I -B checks/marginal/verify.py --replay
python3 -I -B checks/exclusion/verify.py --replay
python3 -I -B checks/anc/fair.py
python3 -B checks/anc/bias.py
~~~

## Varying the last example

For $1\le k\le80$, fix $\epsilon=1/40$ and replace $\eta$ by $k/10^6$ in Section 6. Every resulting matrix is a rank-four state. The perturbation of $\alpha\otimes\tau$ has operator norm at most $(0.1+0.00008+0.05+0.02)/2=0.08504$. On its support the product has smallest eigenvalue greater than $0.21(1/2-3/40)=0.08925$. All terms vanish on the orthogonal complement, and the two added qutrit contrasts are traceless.

Write $d=10^6$. In $Q$ the diagonal of $N_X$ is $(k,0,-k)/(3d)$. In $R$ it is $(-4k,d/10+2k,-d/10+2k)/(9d)$. Summing the squares divided by the corresponding probabilities gives the two variances. The [interactive example](https://nazeeh111.github.io/research/cqc-2x3/#one-readout) evaluates (1) with integers before displaying rounded values. The test applies for $1\le k\le54$.
