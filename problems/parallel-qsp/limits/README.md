# How a narrow cluster changes the optimal split

[Read the paper](../paper/loss.pdf) · [Go to the example](../paper/loss.pdf#page=26) · [All 30 bounds](limits.csv) · [Lean proof of the finite test](../lean/PQSP/Cluster.lean)

At degree 65,536, how much can the answer change if we spread out a repeated root by a distance of order $1/n$? Here the optimal cost falls by nearly a factor of three. All three polynomials have a simple root at zero. The other roots lie close to the midpoint. The loss from splitting into *individual linear factors* is nearly identical, as Figure 8 shows. The cheapest *balanced split* changes substantially.

| Spread $\gamma$ | Distinct roots | $K_2/\sqrt n$ at $n=65{,}536$ | Limit as $p$ grows |
| ---: | ---: | ---: | ---: |
| 0 | 2 | 2.3304039689 | $\sqrt{2\mathrm e}$ |
| 2 | 65,536 | 1.4135921067 | $\sqrt 2$ |
| 4 | 65,536 | 0.8574574839 | $\sqrt{2/\mathrm e}$ |

Values are rounded down. The next decimal tick is a rigorous upper bound. The results are for this family. The paper proves a larger extremal constant exists as a maximum over finite lists, without identifying its numerical value.

## What a file describes

Use $I=[0,1]$. The degree $n=2^p+b$ is the amplitude degree. The normalized nonnegative response on $[-1,1]$ is $|P((1+x)/2)/P(1)|^2$, of degree $2n$. Write $k=n-1$. The file `window-p-b-gamma.json` gives integers for the progression

$$
r_j=\frac{\text{first numerator}+(j-1)\,\text{step}}{\text{denominator}},\qquad
z_j=\frac{r_j}{1+r_j},\qquad P(x)=x\prod_{j=1}^k(x-z_j).
$$

Both programs reconstruct the first numerator from the series in Section 9 of the paper. The first factor takes the first $q=\lfloor n/2\rfloor$ sites. The other takes the rest and the zero. Dividing each linear factor at $z_j$ by $1-z_j$ gives the normalized product identity for every real $x$.

For the entire progression and its final $k-q$ terms the readers verify

$$
1<r_j<3,\qquad \prod r_j\le\mathrm e\sum (1+1/r_j).
$$

This proves that both products containing the zero have their maximum modulus at one on the whole interval. For $x\ge1/2$ each linear factor is bounded by its value at one in modulus. For $x\le1/2$ the normalized product is bounded by $x\exp(-x\sum 1/z_j)\prod r_j\le 1$. The first factor has maximum modulus at zero. Its cost is $\prod_{j=1}^q r_j$.

Any competing balanced split has at least $q$ sites in the row without the zero. Testing that row at zero and the other at one costs at least as much. This proves optimality for all splits, including repeated sites and odd degrees. The tests require no grid, root recovery or floating-point logarithms.

## Reproduce

Use Python 3.12 with the standard library. From `problems/parallel-qsp/` run

~~~sh
python3 -BSO software/profile_samples.py limits/window-8-1-2.json
python3 -BSO software/profile_samples.py limits
python3 -BSO software/profile_verify.py limits
python3 -BSO software/test_midpoints.py
python3 -BSO software/profile_arithmetic.py
python3 paper/build.py --match loss
~~~

The final command uses TeX. Omit `--match` to allow a different PDF byte stream on another TeX installation.

- [The producer](../software/profile_samples.py) uses exact reciprocal sums and a lower bound on $\mathrm e$ through $1/16!$. Use `--build` with a fresh directory to generate the data. It checks existing files and writes only missing entries. Each input is a separate checkpoint.
- [A second reader](../software/profile_verify.py) imports no producer code. It uses the largest ratio in each reciprocal term and $2.71828<\mathrm e$, sums the defining series backwards and checks both decimal ticks by integer inequalities.
- [Nine regression tests](../software/test_midpoints.py) cover both parities, five spreads, damaged inputs, incorrect prices and preservation of existing files.
- [Additional arithmetic checks](../software/profile_arithmetic.py) exercise the spacing argument on a rational grid, factor estimates and every legal selection in small rational lists. These finite checks do not prove the asymptotic claims.
- [Spacing](../lean/PQSP/Spacing.lean) and [Cluster](../lean/PQSP/Cluster.lean) check the arithmetic restriction and the continuous optimality test under explicit hypotheses. The [Lean instructions](../lean/) describe their coverage.

The method is exact for this family. It assumes the known factorization of the amplitude and gives no time or noise estimate for quantum hardware.
