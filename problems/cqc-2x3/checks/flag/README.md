# Mutual information under binary mixing and complementary measurements on a qutrit

[Paper](../../paper/flag.pdf) · [LaTeX](../../paper/flag.tex) · [Source archive](../../paper/arxiv/flag.tar.gz) · [Lean 4 coverage](../../lean/Flag.md)

## Reproduce the article

Run the following in this directory. The four proof checks use the Python standard library, version 3.10 or newer.

~~~sh
python3 -IB replay.py
python3 -IB bundle.py --replay --build --compare
~~~

The second command verifies the archive against the sources, runs the same checks in an empty directory and typesets the article there using pdfLaTeX three times. It rejects duplicate, nonregular, missing, changed and extraneous files. Exact PDF identity needs the original packages, fonts and TeX engine. On another installation use `--build` without `--compare`. The [manifest](inputs.sha256) pins the six ancillary Python files.

## What each check establishes

- [weights.py](weights.py) substitutes a 25-term lower sum into the qubit Hessian test. It uses Bernstein subdivision with rational coefficients. Up to reflection the seven vertices in equation (8) need 2, 7, 3 and 3 terminal intervals. The code stops with an error on any unresolved interval.
- [angle.py](angle.py) checks each supporting line and the three Bernstein values for every interval and line in Section 4. It makes 144 radical comparisons, of which 99 need squaring. Exact integration gives $54\mathcal A<19833/100000$. This proves coverage above $0.80167$ in normalized Haar measure, using the analytic reduction of Section 4.
- [endpoint.py](endpoint.py) checks equation (14) with 49 coefficients on 17 terminal intervals plus a geometric tail at one rational point. The number $c_*$ lies between $0.790675521305$ and $0.790675521306$, with the upper endpoint excluded.
- [examples.py](examples.py) checks the rational calculations in Section 6, including the block floors, Bloch radii, probability ratios, weight comparison, and coherence budget. The qubit with unit Bloch radius contributes no entropy. The resulting lower bound on the gap for the specified coherent perturbations is $24733/4096000000$ nats, strictly above $1/200000$ nat.

From a source archive one can also run `python3 -IB anc/replay.py` after extraction. All sign calculations are deterministic.

## Independent numerical checks

With NumPy installed, `python3 -IB physical.py` reconstructs the states, measured probabilities and entropies on positive eigenvalues. The two direct sums have gaps about $0.03886744849$ and $0.26968963611$ bits. The coherent example has gap about $0.03886741832$ bits. A second set of checks exercises 144 quantum mixtures, 12 rare-event limits and 360 compressions to a plane. These are checks of implementation and interpretation. The proof uses the analytic inequalities and exact arithmetic above.

The coverage bound concerns lines for which every block diagonal state satisfies the inequality. The remaining fraction is an upper bound on the set left undecided by the test. Theorem 5.2 gives the small-plane-weight asymptotic of that set using the exact admissibility criterion. The general sign remains open.
