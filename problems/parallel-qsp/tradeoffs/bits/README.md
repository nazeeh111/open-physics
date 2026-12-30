# What the success bit reveals in parallel quantum signal processing

Each trial uses $k$ fresh copies of the same density matrix. Run $k$ polynomial tests in parallel and retain only whether every test passed. The assignment of roots to tests is known. The experimenter receives no cycle sign, no individual test results and no other state data.

The [paper](bits.pdf) compares two choices. An experiment can vary the assignment each round, or it can always put one endpoint root in each slot. The target is

$$
T=\operatorname{tr}(\rho^k R(\rho)),\qquad
R(x)=\left[\frac{x^{2(q-1)}(1-x^2)}{p}\right]^k,
\qquad p=\frac{(1-1/q)^{q-1}}q .
$$

The width $k$ is even. The degree limit $q$ applies to each amplitude. Each test uses the squared modulus divided by its maximum squared modulus on $[-1,1]$.

## A way to see the difference

Set $k=q=2$ and take a spectrum $(x,1-x)$. The two tests $t(1-t)$ and $t(1+t)$ give exactly the same joint success probability $9/4096$ at $x=1/2$ and at some $x$ between 0.84576249 and 0.84576250. Yet the targets are $9/32$ and about 0.47482. No amount of repetition distinguishes those inputs with this pair. Switching to $t^2$ and $1-t^2$ distinguishes them. The first figure compares the two experiments.

## What is proved

* **Changing the assignment.** Fix even $k\ge6$ and take $q$ sufficiently large depending on $k$. Two spectra agree in all success probabilities exactly when they agree in the power sums of orders $\ell,\ell+2,\ldots,\ell+2k$ for $\ell=2q+1-2k$. The missing order is $\ell+1$. The proof supplies a list of $2k+1$ assignments sufficient for this equivalence.
* **Rank and accuracy.** Under a rank bound of $2k+1$, exact probabilities determine the spectrum. The step from the power sums to uniqueness is also an instance of [Melánová, Sturmfels and Winter, Proposition 24](https://doi.org/10.1080/10586458.2022.2061650). For larger ranks the supremum of the target gap at identical probabilities has order $n^{1-k}(H/(2k))^n$, where $n=2q-1$ and $H=(1-1/k)^{k-1}/k$. If there is no fixed rank bound, the uniform finite-trial criterion also sees limiting spectra with missing mass. This can change the exponential rate at widths six and eight.
* **One fixed assignment.** Give every slot one endpoint root. For any fixed even $k\ge2$ and sufficiently large $q$ the paper gives a one-variable formula for half the target diameter $b^\circ$ at identical probabilities, and the minimax order of the number of trials at all accuracies above $b^\circ$ up to $1/48$. The estimator for this rate needs only a count and at most one scalar bisection.
* **Finite degree.** The mixed contribution is largest on a two-level state for every even $k\ge2$ and every $q\ge2$ in the fixed separated assignment. At $k=4$, $q=16$, with all finite ranks allowed, the exact ambiguity is bracketed between $5.7763059111569740\cdot 10^{-25}$ and $5.7763059111569741\cdot 10^{-25}$.

The power-sum equivalence is a statement about exact probabilities. For varying assignments the trial estimate still involves optimization over spectra. The estimator below applies only to the separated assignment. The model excludes other measurements, including measurements that return a sign. Trial counts omit the cost of state oracles, gate synthesis, and classical arithmetic.

## Run the count estimator

Use CPython 3.12 and the standard library. Run from this directory or from `anc/` in the unpacked source archive. No internet access or numerical library is needed for the examples.

```sh
python3 -BSO software/plain_estimator.py 4 16 1/100 1/20
python3 -BSO software/plain_estimator.py 4 16 1/100 1/20 --counts 800000 773952923360594
```

The arguments are width, degree, error and failure probability. Pass integers, fractions or decimal strings. Use `--rank d` for a known rank bound of at least two. The default permits all finite ranks. The two counts are successes and total independent trials, in that order. Choose the number of trials in advance. The estimate applies when each trial uses $k/2$ tests with $t^{q-1}(1-t)$ and $k/2$ with $t^{q-1}(1+t)$, divided by their norms.

The first command returns a conservative sufficient budget valid at every degree at least two for which this bound is conclusive. The second command uses an illustrative count. The midpoint estimate lies between 0.833339583333 and 0.833339583334. Its 95% confidence interval, rounded outwards, is [0.828774999999, 0.837904166667]. Add `--exact` to see the fractions used internally. All error comparisons use exact endpoints.

For a fixed trial count the interval has coverage at least $1-\delta$. The event of both reporting a narrow interval and missing the target by more than $\eta$ has probability at most $\delta$. This guarantee is unconditional. For a wider interval the program also reports an estimate for the asymptotic theorem. Its analysis requires sufficiently large degree at fixed width, error above the ambiguity, and the asymptotic budget with a sufficiently large multiplier. The code does not infer these assumptions from the observed count.

## A tighter certificate for four slots

```sh
python3 -BSO software/peak_check.py
python3 -BSO software/bit_example.py
python3 -BSO software/bit_example.py --successes 56000
```

The [finite certificate](software/bit_example.py) recomputes two continuous maxima by rational Bernstein subdivision. It excludes the part of the interval that would prevent matching success, proves the ambiguity bounds and encloses the largest second moment. Upper and lower bounds on the final trial expression, including the logarithm, isolate one integer ceiling.

The [independent reader](software/peak_check.py) rebuilds both polynomials from the recurrence $L_0=2$, $L_1=1$, $L_j=L_{j-1}-tL_{j-2}$ for $L_j=x^j+(1-x)^j$ and $t=x(1-x)$. It uses the identities

$$
256 S_2=[(L_{31}+L_{33})^2-4L_{32}^2]^2,
\quad
256 E_2=256 S_2-\sum_{j=0}^4 (-1)^j\binom4j L_{124+2j}.
$$

For each derivative $P$ of degree $b$, it forms $(4+4y)^bP(y/(4+4y))$. In increasing degree, the nonzero coefficients comprise one positive block followed by one negative block. Their lengths are 4 and 57 for success, 18 and 16 for the mixed term. Dividing by the highest power in the first block makes the result strictly decreasing on $y>0$ with a unique crossing. The reader bounds the maximum by 384 exact bisections in $t$ and a derivative bound from the sum of absolute coefficients. It also uses a separate positive series for the logarithm. Neither reader imports the other.

At $k=4$, $q=16$, error $1/100$ and failure probability $1/20$, the following counts suffice.

| Estimator | Trials | Input copies |
|---|---:|---:|
| Confidence interval from the first script | 773,952,923,360,594 | 3,095,811,693,442,376 |
| Centered transform of the bit | 52,383,689,825,805 | 209,534,759,303,220 |
| Same transform using a sign on success | 52,383,689,825,805 | 209,534,759,303,220 |

The second script accepts an optional count at exactly 52,383,689,825,805 trials. The illustrative count of 56,000 gives a centered estimate within [0.861838559256541186, 0.861838559256541187]. The interval printed here encloses that arithmetic result, distinct from the statistical error guarantee. The last two rows give the same sufficient ceiling for their respective estimators. Nothing here says their minimum sample counts agree. These are computations on specified inputs and test counts, with no hardware data.

## Reproduce the checks

```sh
python3 -BSO software/spectrum.py
python3 -BSO software/figures.py
python3 -BSO software/bit_tests.py
```

* [Spectrum checks](software/spectrum.py) use modular minors at widths 6, 8, 10 and 12 and exact rational arithmetic for the conic tests, 440 interpolation bounds, 12 trace-preserving tangents, 378 marginal derivatives and 1,764 Bernoulli distance comparisons. A limiting pair is approximated with 256 equal small masses and its residual information is bounded over every allocation. Differentiating the moment conditions checks the tangent calculation. The proof that the whole path exists is analytic.
* [Figure checks](software/figures.py) verify the first example, 98 designs of even widths from six through 200, the sign changes and the 325 plotted points. The `--plot` option prints the source of `profiles.tex`. To compare a fresh run against the TeX data, use `python3 -BSO software/figures.py --plot | diff - profiles.tex` from the source checkout, or use `../profiles.tex` from `anc/`.
* [Estimator tests](software/bit_tests.py) check 152 direct label sums, 94,780 strict merges, 5,031 binary values and 671 count examples in the square-root confidence event. Additional tests reject invalid inputs and cover the zero endpoint and unit mass using exact arithmetic. A stress case at $k=2$, $q=8$ uses a constructed 137-digit trial budget. An exact bisection brackets a binary pair with the same success law. The rank-two estimator works on that pair at a tolerance less than $10^{-62}$ below the threshold for unrestricted rank. This is a test on a particular pair, without a claim of uniform finite-rank accuracy at degree eight.

No part of this paper depends on sampling a grid to determine a continuous maximum. The arguments for all degrees and ranks specified in the theorems are mathematical proofs. The bundled Python programs check the named finite examples. No Lean formalization of these new statistical theorems is claimed.
