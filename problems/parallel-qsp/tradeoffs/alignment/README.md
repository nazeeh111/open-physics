# Sharp bounds for balanced polynomial factors from endpoint data

[Read the paper](alignment.pdf) · [LaTeX](alignment.tex) · [Source and data](arxiv/alignment.tar.gz) · [Factorizer](algorithm/README.md) · [Lean 4](lean/README.md)

A single large maximum can turn into several smaller maxima at different points when a polynomial is split. This paper asks how expensive that split must be if the degrees of the pieces differ by at most one. In parallel quantum signal processing the same ratio controls normalization of a product of amplitudes.

## Try an exact example

Split a degree-12 polynomial into four cubic factors. Eleven roots are at $1/88$. The remaining root is at $-1$. Put that exceptional root with two of the others. Every feasible split has this form up to a permutation. The full product and the exceptional packet peak at $+1$, while the three pure packets peak at $-1$. The cost is exactly $(89/87)^9$.

Run these commands with Python 3.12 and its standard library. In a checkout, start next to this file. In the extracted archive, start in `anc/`.

```sh
out=$(mktemp -d)
python3 -BSO algorithm/saving.py check examples/marker.json examples/marker.proof.json --bits 36
python3 -BSO algorithm/solve.py examples/marker.json "$out/plan.json" --bits 32
python3 -BSO algorithm/confirm.py examples/marker.json "$out/plan.json"
```

The saved witness checks the identity, the analytic saving and continuous norm enclosures. The short argument above supplies optimality for this particular inventory. An interval alone proves a cost for the displayed split.

## Which method should I use?

| Goal | Starting point |
| --- | --- |
| Compute a split for a new list of real or complex roots | [Select and recheck a plan](algorithm/README.md). Use `solve.py` and `confirm.py`. |
| Guarantee a saving with binary multiplicities, without finding a norm | [Deficit algorithm](algorithm/guide.md). Use `saving.py make` and `saving.py check` without `--bits`. |
| Reproduce the first-packet rounding proof | [Compressed traces](moment/README.md). This folder alone uses coordinates on the unit interval. |
| Compare with all small minima | [Sixty cases and 8,400 partitions](small/README.md). |
| Compare with proved optima having interior peaks | [Fourteen filters](comparison/README.md). |

These tools take roots with multiplicities. For coefficient input, use the [coefficient and root tools](https://github.com/nazeeh111/open-physics/tree/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/factor). Factoring arbitrary coefficients exactly is a separate problem. The general spatial refinement and the polynomial-time list of all candidate rules in the manuscript are mathematical constructions. The software implements the methods described above.

## The exact part of the answer

Let $n$ be the degree of the amplitude, $k$ the number of factors, $q=\lfloor n/k\rfloor$, $Q=\lceil n/k\rceil$ and $\theta=(Q-1)/(n-1)$. The amplitude cost $K$ is the product of the factor norms divided by the full norm. All norms use the entire interval $[-1,1]$. Let $L$ be the log cost when each linear factor has its own slot. The effective count $Z$ adds $(1+|z|)^{-2}$ over roots with repetitions. Taking $u=n$ drops the effective count constraint.

For $0<u\le n$, $0\le\Lambda\le\log(1+u/k)$, the worst optimal log cost under $Z\le u$ and $L\le\Lambda$ is

$$
       (1-\theta)\Lambda+E,\qquad 0\le E\le C\frac{\Lambda}{kq}.
$$

* **All degrees.** The remainder is zero if $\theta\Lambda\le7/20$. The deficit algorithm guarantees $\log K\le L-\min(7/20,\theta L)$ even outside the first range.
* **Growing width and degree.** The remainder is zero on the entire first range once both $k$ and $q$ are sufficiently large. The proof does not give numerical cutoffs.
* **First failure.** For each sufficiently large $q$, the largest initial interval in $\Lambda/k$ common to all widths and degree remainders ends at the positive solution $t_q$ of
  $1-e^{-2t_q}=(q-1)(e^{2t_q/(2q-1)}-1)$.
  It tends to $0.796812\ldots$. Three real root locations already break equality arbitrarily close above $t_q$. The [exact checks](software/close.py) include examples within $10^{-50}$ of it at $q=32$ and $q=100$.
* **Beyond the boundary.** The paper gives first-order corrections of matching size at widths two and three. Some intermediate values are open. The exact intervals refer to a fixed allowance, which can differ from an allowance that depends on each input's actual effective count.

For higher losses the paper gives a finite maximum over integer counts, a sharp sparse-exception law and effective-count estimates. It does not settle the unrestricted leading coefficient when both $k$ and $q$ grow. The [prior joint bounds](https://github.com/nazeeh111/open-physics/blob/652453e41c8185db5d124d30a5ad2fca00b7b221/problems/parallel-qsp/tradeoffs/frontier/frontier.pdf) leave it between $1/4$ and $1/3$.

## Benchmarks and limitations

The selector certifies all 60 small minima. The direct deficit allocation reaches 52, the initial sorter 20, the reverse-load rule 55 and the earlier polished search 58. The small inputs all exercise the last-fill branch of the sorter. A second set of 60 exhaustive tests includes unequal degrees. On the fourteen two-probe filters the selector gets within $2\cdot10^{-7}$ of the optimum in relative amplitude cost. Every reported improved value remains strictly above that optimum.

For the stated ideal observation model on those filters, the optimum and the improved split both give 128,459 sufficient trials per input. The unmodified sorter gives 234,523,602,727 on the two largest. These are sufficient range bounds for a specified estimator. They do not establish a lower bound on measurements, query complexity or runtime for all quantum algorithms. See the manuscript for the sampling tolerance and confidence level.

## Reproduce

The following commands are independent of the optimizer's prior working directory. The filter replay can take substantially longer than the small cases.

```sh
python3 -BSO algorithm/replay.py
python3 -BSO algorithm/test_plans.py
python3 -BSO algorithm/test_plans.py --probes
python3 -BSO algorithm/guarantee_test.py | diff -u algorithm/expected.txt -
python3 -BSO algorithm/test_saving.py
python3 -BSO moment/study.py | diff -u moment/expected.txt -
python3 -BSO small/compare.py --match
python3 -BSO comparison/controls.py
python3 -BSO comparison/family.py
python3 -BSO comparison/exact.py
python3 -BSO comparison/compare.py --match
python3 -BSO software/audit.py | diff -u software/audit.txt -
python3 -BSO software/growthcheck.py | diff -u software/growthcheck.txt -
python3 -BSO software/two_roots.py
python3 -BSO software/boundary.py
python3 -BSO software/obstruction.py
python3 -BSO software/close.py
python3 -BSO software/curvature.py
python3 -BSO software/packets.py
python3 -BSO software/onset.py
python3 -BSO software/refinement.py
python3 -BSO software/menu.py
```

[The two-location generator](software/two_roots.py) gives high-precision diagnostics. Its decimal stationary-point tests are separate from the exact and outward-rounded certificates. The remaining finite scripts test proof steps with integer or rational arithmetic. [The formalization](lean/README.md) covers ordered lists with attainment, pointwise decay and the one-packet rounding estimate with explicit constant 177. The passage to continuous maxima, the full extremal theorems, the later thresholds and the software remain outside Lean.

From a checkout use `python3 -BSO build.py --match` to check the deterministic source list, unpack the release and compare a fresh PDF byte for byte. For a different TeX installation omit `--match` to check compilation without the byte comparison. The release uses pdfLaTeX with Latin Modern, AMS-LaTeX, microtype and TikZ. For a direct build from the source archive run `pdflatex -no-shell-escape alignment.tex` three times at the archive root. No network, external figures or shell escape are needed for the PDF.
