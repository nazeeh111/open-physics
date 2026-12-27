# When almost identical filters cost different amounts

[Paper, Sections 3–4](../paper/stability.pdf) · [60 checked cases](certified.csv) · [Independent checker](../software/ring_check.py) · [Separate arithmetic check](../checks/rings/replay.py)

Take a filter that estimates the trace of the 32,772nd power of a density matrix. Its polynomial has degree 16,386. The two factors can have degree at most 4,097 each. Keeping these numbers fixed, a change of at most $2^{-83\,609}$ in the filter on $[-1,1]$ reduces the ideal direct trial bound by a factor of about 1,024.

| Radius | Best direct amplitude $K_2^2$ | Direct trials | Signed trial bound | Uniform change from the first filter |
| --- | ---: | ---: | ---: | ---: |
| [Zero](u2-k2-m4096-r0.proof.json) | 31.999778 | 75,549,672 | 1,037,526 | 0 |
| [$c$](u2-k2-m4096-r1.proof.json) | 3.523226 | 915,841 | 1,037,526 | $\le 2^{-91\,801}$ |
| [$2c$](u2-k2-m4096-r2.proof.json) | 1 exactly | 73,780 | 1,037,526 | $\le 2^{-83\,609}$ |

All three have trace bias below 0.000567. The larger bound 0.045982 is for the unweighted response on $[0,1]$. The factor $\rho^2$ in the trace suppresses errors at small eigenvalues.

**How to use the numbers.** For a fixed input, compare the first row’s direct and signed bounds. The displayed signed method saves more than a factor of 70 in prescribed trials. If the target permits the extra uniform error, the third row gives a single product with the minimum possible amplitude one. The signed column at these degrees uses the explicit construction in (12). Optimizing that expansion could improve it. The [band-pass](../countcuts/) and [sine](../joins/) benchmarks in the earlier papers give examples with a proved advantage for direct factorization against broader signed comparisons.

The counts use $\lceil 73\,780 A^2\rceil$ for outcome magnitude at most $A$. They suffice for sampling error 0.01 at 95% confidence by Hoeffding's inequality under independent ideal trials. Add the trace bias separately. There are two copies per trial in this table. The direct factors have definite parity, so peak query depth is 4,097 in the walk model. These are theoretical guarantees. No hardware was run and no timing, gate noise, state preparation or phase synthesis error is included.

## Why a small change matters

For the table take $m=4096$, $c=113565/268435456$, and $u=2x^2-1$. The polynomial is

$$
 R_r(x)=x^2\frac{(u-c)^{2m}+r^{2m}}{(1-c)^{2m}+r^{2m}}.
$$

At radius zero the high power repeats the same root. At a positive radius the roots in the $u$ plane spread around a circle of radius $r$. The response changes only through the tiny term $r^{2m}$. Yet the spread lets us group the roots differently so that the two factors reach their maxima at a common point.

The checker uses two evaluations. Every factor is bounded below by its geometric mean magnitude at $x=\pm1$. The factor without the exceptional zero at $x=0$ can also be tested at zero. Sorting the ratios between these tests gives a lower bound for **every** admissible split. Inequality (9) of the paper controls the full interval. When the bounds meet, no other split improves the answer. A returned certificate either meets this sorted lower bound or reaches the general lower bound one.

## Check the calculation

Use CPython 3.12 and the standard library. From this directory run

~~~sh
python3 -BO ../software/ring_check.py u2-k2-m4096-r2.json u2-k2-m4096-r2.proof.json --bits 96
python3 -BO ../checks/rings/replay.py
python3 -BOu ../software/ring_batch.py . --regenerate
~~~

The first command checks one external input and assignment with integer and rational enclosures. The second uses nested square roots in place of trigonometric series for the three large examples. It must reject a wrong trial count and an altered assignment. The third checks every row, reproduces the proposed compact assignments, verifies all stored controls, and compares the resulting CSV byte for byte.

To create and then resume a run in a new directory, use

~~~sh
python3 -BO ../software/ring.py u2-k2-m4096-r2.json my-proof.json --bits 96
python3 -BO ../software/ring.py u2-k2-m4096-r2.json my-proof.json --bits 96 --resume
python3 -BOu ../software/ring_batch.py my-study --build
~~~

Repeat the last command after an interruption. A verified compact split, a completed direct search or a completed signed objective can be reused. An unfinished simplex run restarts. Use `--stage direct`, `--stage lp` or `--stage large` with `--build` to build one group of controls first. Run the full batch to create the table. A failed test or a pivot limit gives no certificate.

## General input and factor reconstruction

An input is `[d,k,p,m,c,r]`. Choose $d\in\{1,2\}$, $k\ge2$, $1\le p\le k/2$, and a positive multiple $m$ of $k$. Give $c,r$ as integers or rational strings with $0<c$, $0\le r$ and $c+r\le1/8$. The checker requires the sufficient normalization condition $((1+c)/(1-c))^{md}\le(1+dm/p)^p$. Write $u=T_d(x)$, $y=(1+u)/2$. The response is

$$
 R_r(x)= y^{2p/d}\frac{(u-c)^{2m}+r^{2m}}{(1-c)^{2m}+r^{2m}},\qquad D=dm+p.
$$

For each zero-based index $j$ in a list take the factor

$$
 \frac{u-z_j}{1-z_j},\qquad z_j=c+r\exp(2\pi i(j+1/4)/m).
$$

Multiply these within each list. In the last $p$ lists multiply also by $(1+x)/2$ for $d=1$ or by $x$ for $d=2$. The identity follows from $\prod_j(u-z_j)=(u-c)^m-i r^m$. Each list contains exactly $m/k$ indices. The lower proof permits splitting individual preimages across lists and using unequal loads under the original cap. The construction is sufficient for the certified inputs. Other inputs may require the [general solver](../software/README.md).

## Reading the CSV

- `direct_A_lo` and `direct_A_hi` enclose the optimal squared cost. `direct_W` bounds the weighted proxy $(1+\mathrm{depth})K_k^4$ for the displayed assignment. The linear signal is charged twice its degree as a conservative implementation. We make no claim of a depth minimum.
- `perturbation_bits` gives $b$ for a uniform difference at most $2^{-b}$ from the input with $r=0$ and the same other parameters. It is empty on the reference input. `trace_power`, `trace_bias` and `response_error_01` use (10) and (13).
- For 18 small cases, `control` reports independent verification by expanding the rational coefficients and searching the general partition problem. `covered` means a certified relative guarantee. `universal` uses the lower bound one. The compact proof separately certifies an exact minimizing split on every row.
- For 18 small even cases, `word_A` rounds up the exact optimal signed amplitude. `word_W_lo` and `word_W_hi` bracket the optimum with square-root query weights. These are distinct optimizations. The checker prices all packable products of squared Chebyshev polynomials, including the constant. `appendix` and `reflection` are the descending Appendix E and degree-capped recurrence comparisons. Check the depth column before comparing costs.
- The two groups overlap in nine cases. The other 33 cases use the compact proofs. `word_A_bound` and `word_trial_bound` report the separate analytical upper bound for the two-thread even family. Empty entries indicate an inapplicable or uncomputed comparison. The exact LPs can have many columns and the general direct search can be exponential.
