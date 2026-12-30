# Optimal factorization and unbiased scores for a spectral window in parallel quantum signal processing

Pairing the zeros at $-1$ and $+1$ gives the unique best placement for this spectral window. It also gives the best unbiased score for a direct cycle measurement with one joint success bit and a sign. A randomized choice of placements and arbitrary real scores on all four outcomes cannot improve the worst variance or worst second moment. Each missing pair costs a factor of at least **four** for the direct score. This factor is sharp uniformly in the width, for the squared multiplier, the raw second moment and the variance. For variance alone the best factor at a fixed width is larger. For instance, it is $\sqrt{17}$ at four slots. The appendix gives the exact formula for every width.

The result applies to an even number of slots $k\ge2$ and an integral degree cap $q\ge2$. Each rule is fixed for all density matrices of rank at most a chosen bound $n\ge2$, or for all finite density matrices. The actual rank is hidden. The rule sees its own table, bit, sign and private randomness. The result does not address biased procedures, multi-trial decisions, richer measurements or general quantum complexity.

A radius $D$ limits the deviation of each slot's count from the average count of that root. Below $1/2$ this is impossible. From $1/2$ inclusive to one exclusive every slot must have exactly one endpoint root, forcing the separate assignment. For $D\ge1$ the paired assignment is optimal. All locations and multiplicities are exact.

## A measurement budget

At **four slots and degree cap sixteen**, the paired allocation has a sufficient budget of **1,188,015 independent rounds** under the raw second moment guarantee. Each round consumes four copies of the input, for **4,752,060 copies**. With the same assignment, using only the payoff range gives 24,663,927 rounds. Both guarantees target absolute error 0.01 and failure probability at most 0.05.

These are sufficient counts for the specified estimators under ideal independent sampling. They do not establish how many rounds any algorithm must use. The calculations cover the exact polynomial and ideal measurement law. The copy counts charge the input registers in each direct trial. They assume separate access to a signal encoding of the state. Preparing that encoding can itself require resources. Circuit synthesis, hardware errors, state preparation and classical execution costs are outside the model.

## Check the main result

Use Python 3.12 and the standard library. Run these commands in this directory, or in `anc/` after extracting the source archive. All commands run with bytecode caching, site packages and assertions disabled.

~~~sh
python3 -BSO software/beta_check.py cases/k04-q016.json --k 4 --q 16 --eta 1/100 --delta 1/20
python3 -BSO software/beta_check.py --compare cases/results.csv cases/*.json
~~~

The [complete table](cases/results.csv) contains 26 rows from 13 experiments. Each proof is a self-contained JSON file. The checker imports no generator or project module. For the four-slot example the full integer counts are

| Assignment | $A=K^2$ | $K^4$ | Worst raw moment $V$ | Range rounds | Raw moment rounds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Separate | $8.0620\cdot10^8$ | $6.4996\cdot10^{17}$ | $7.1002\cdot10^8$ | 47,952,481,125,737,384,419,328 | 52,383,689,825,805 |
| Paired | 18.284 | 334.30 | 16.103 | 24,663,927 | 1,188,015 |

The displayed scales are rounded. The CSV gives outward-rounded intervals, exact integers for the round counts and the corresponding copy counts. Read large count columns as text if your spreadsheet truncates integers after 15 digits. Every bound is recomputed on the continuous domain. No conclusion depends on the plotting precision.

## What changes between the assignments?

For even $k$ and integer $q\ge2$ the target is

$$
 T(\rho)=\operatorname{tr}(\rho^k R(\rho)),\quad
 R(x)=\left(\frac{x^{2q-2}(1-x^2)}{p}\right)^k,\qquad
 p=(1-1/q)^{q-1}/q.
$$

Take $k/2$ copies of each of two factors.

| Assignment | First factor | Second factor |
| --- | --- | --- |
| Separate | $x^{q-1}(1-x)$ | $x^{q-1}(1+x)$ |
| Paired | $x^q$ | $x^{q-2}(1-x^2)$ |

After scaling the amplitude product by $p^{-k/2}$ the squared product is exactly $R$. Write $w_i=|F_i|^2$ for the unscaled functions and $M_i=\max_{[-1,1]}w_i$. Each slot uses the effect $w_i/M_i$. The joint success bit $J$ and cycle sign $\sigma$ yield a signed payoff $X=A J\sigma$ with

$$
 A=(M_1M_2)^{k/2}/p^k,\qquad Lw=\sum_j\lambda_jw(\lambda_j),
$$

$$
 \mathbb E X=T(\rho),\qquad
 \mathbb E X^2=(A/p^k)\big((Lw_1)(Lw_2)\big)^{k/2}.
$$

The eigenvalues $\lambda_j$ are nonnegative and sum to one. The norm is taken on $[-1,1]$, while density matrices have spectra in $[0,1]$.

**Pure control.** A pure state gives zero target and zero raw second moment.

**Mixed control.** The equal mixture on two levels gives target $2^{1-k}R(1/2)$ and moment $A R(1/2)$. At four slots and cap sixteen its target is less than $10^{-31}$.

**Large target.** At the two eigenvalues $x_0=\sqrt{1-1/q}$ and $1-x_0$, the first contribution to the target is exactly $(1-1/q)^{k/2}$. The remaining term is at most $2^{-k}R(1/2)$. The target is therefore at least $225/256$ in the four-slot example. The second moment there is at least $A(1-1/q)^{k/2}$ by retaining this eigenvalue in each marginal.

## Inspect one trial

~~~sh
python3 -BSO software/trial.py
~~~

This worked example prints the two normalized amplitude lists and all four outcome probabilities. On the two-level spectrum $(31/32,1/32)$ the trace lies in $[0.8802751493,0.8802751494]$. The probability of a positive success is about $1.09\cdot10^{-9}$ with separated roots and $0.0481$ with paired roots. Both negative success probabilities are below $10^{-42}$. The script sums all sixteen index words exactly, checks them against the marginal-product law and repeats with the two equal eigenvalues. Equal eigenvalues still label different eigenvectors. All printed intervals round outward.

## Certifying the worst raw moment

The bound is a supremum over all finite-dimensional density matrices. In the **binary** model, both factors' squared values are nondecreasing up to $1/2$. When all eigenvalues lie below $1/2$, the equal pair bounds both marginals. Otherwise keep the largest eigenvalue $x$ and replace all smaller ones by $1-x$. Both marginals can only increase. The maximization therefore reduces to $x\in[1/2,1]$.

The paired case at **cap two** is different. Here $Lw_1=s_5$ and $Lw_2=1-2s_3+s_5$ for $s_j=\sum_i\lambda_i^j$. Setting $x=s_5^{1/5}$ and using $s_3\ge s_5^{3/5}$ bounds their product by $x^5(1-2x^3+x^5)$. A spectrum consisting of $x$ and successively more equal eigenvalues of total mass $1-x$ approaches this bound. No finite spectrum attains its positive maximum. The record calls this limiting model **dust**. In this case the CSV interval for $x$ refers to the limiting parameter.

The generator bisects the derivative of the factored formula. The checker independently expands the univariate polynomial. For the binary model it uses the variable $t=(2x-1)^2$ and the recurrence for the sums of powers of the two eigenvalues. For the exceptional model it uses $t=x$. If the derivative is $D$ of degree $h$, the coefficients of $(1+z)^h D(z/(1+z))$ must have strictly positive terms followed by strictly negative terms when zeros are omitted. Dividing by the highest positive power makes the sign change unique on the entire positive axis. The checker then proves the proposed cell straddles this maximum. It obtains a lower bound at the left endpoint and a global upper bound by bounding each positive factor on the whole cell.

All certificate endpoints are integers or rational pairs. The cell in the JSON is $[j,j+1]/2^b$ where $j$ and $b$ are the stored left index and bit count. Each stored moment endpoint is divided by $2^{\text{moment bits}}$. The supplied moment intervals have absolute width at most $2^{-95}$. The JSON also encodes $p$, the exact squared scales, the exact controls and the logarithm bracket. The checker computes the two assignments directly. The analytic optimality comparison with other assignments belongs to the accompanying mathematical argument.

## Round counts and postprocessing

The range guarantee uses the sample mean and $N=\lceil 2K^4\log(2/\delta)/\eta^2\rceil$. The raw moment guarantee uses $V_+$, the checked upper bound on the worst $\mathbb E X^2$. Put $t=\eta/V_+$ and average $6X/(6+(tX)^2)$ over $N=\lceil 2V_+\log(2/\delta)/\eta^2\rceil$ independent identical rounds. This transformed statistic can be biased. Its exponential bound controls the two tails about the original mean. The method follows the direct joint-success law and rational statistic in Sections 21–22 of [Tradeoffs](https://github.com/nazeeh111/open-physics/blob/718e9297b8f0ba1306771dba9bf523c714548671/problems/parallel-qsp/tradeoffs/paper/tradeoffs.pdf).

The logarithm is bracketed using powers of two and a positive series with rational tail bounds. The verifier requires both endpoints of the logarithm bracket and both moment bounds to give **the same integer ceiling**. The checked count therefore also equals the ceiling obtained from the exact supremum.

For the raw moment statistic, only the numbers of positive and negative successes are needed. All other rounds contribute zero. This example uses hypothetical counts to illustrate the interface.

~~~sh
python3 -BSO - <<'PY'
import sys
sys.path.insert(0, 'software')
from beta_check import estimate, read, display

certificate = read("cases/k04-q016.json")
value = estimate(certificate, "paired", positive=57000, negative=0)
print(display((value, value)))
PY
~~~

The returned value is a Python Fraction. For the hypothetical histogram above the displayed interval is $[0.877227995,0.877227996]$. The function uses the verified sample size for the selected plan. It rejects counts outside the permitted sample-size range or with too many successes. Independence, correct sign acquisition and completion of all rounds are experimental assumptions.

## Generate or resume

To generate a new example, specify a fresh file path. The `rows` records list the exponents of each repeated **amplitude** in the order $t,1-t,1+t$. A vector $[14,1,1]$ means $t^{14}(1-t)(1+t)$. Each slot uses the amplitude divided by the square root of the recorded squared norm. Squaring then gives the implemented probability.

~~~sh
python3 -BSO software/beta_solve.py trial.json --k 6 --q 5 --eta 0.01 --delta 0.05
python3 -BSO software/beta_check.py trial.json --k 6 --q 5 --eta 1/100 --delta 1/20
~~~

If the flags are omitted, the generator uses $k=4$, $q=16$, $\eta=1/100$, $\delta=1/20$. The default checker display includes the settings. CSV comparison checks the supplied input set. The fixed study also checks which cases are expected. Supply expected flags as above to bind a certificate to your intended experiment. Use the CSV flag to write a table to standard output.

~~~sh
python3 -BSO software/beta_study.py cases --resume
python3 -BSO software/beta_tests.py --sweep
~~~

To rebuild everything in a fresh directory, give **beta_study.py** a new directory name without the resume flag. Use one writer per study directory. Resumption is at completed-file boundaries. It rechecks every existing record before filling missing files. If an earlier CSV exists, it compares the full reconstructed table first. An interruption during a write can leave a partial record, which the checker will reject. It refuses unexpected entries and altered counts. It never replaces an existing record or table. A damaged record needs a fresh path or restoration from a verified copy.

## Limits and tests

The certificate generator and checker accept even $2\le k\le32$, any integer $2\le q\le128$, and $kq\le512$. The CLI accepts positive decimal probabilities or fractions below one, up to 24 characters, with reduced denominator less than $2^{32}$. The normal Python 3.12 integer conversion limit is sufficient. The checker limits JSON inputs to 128 KiB and integer tokens to 3,200 characters. The solver stops at 288 moment bits or 1,024 cell bits if it cannot certify the necessary signs or ceilings. These are implementation limits.

The sweep tests both scalar models at every cap from 2 through 128. It also checks the normalization and raw moment on explicit finite spectra, the exceptional limit, estimator histograms, outward CSV formatting, altered proofs, invalid settings and duplicate keys.

### Independent diagnostics for the proofs

~~~sh
python3 -BSO software/check.py
python3 -BSO software/dual.py
python3 -BSO software/fixed_check.py
python3 -BSO software/rank_check.py
python3 -BSO software/resume_test.py
python3 -BSO software/figures.py
~~~

- **check.py** tests 5,280 choices of spectrum, cap, width and placement, with all integer partitions of 15 scaled to trace one. It also compares 240 affine mixtures and checks the rational constants in the localization arguments.
- **dual.py** enumerates row multisets and certifies the direct and sign-conditional inequalities on whole intervals. It covers 406 competing tables. At $q=3,4,6,9,15$ the sweep starts at $m=k/2=1$ and ends at $m=5,4,3,3,2$ respectively. To establish positivity on the test intervals, it makes a fractional linear substitution and checks the signs of the resulting coefficients. It checks 70 variance and tangent inequalities at degree two through $m=5$.
- **fixed_check.py** checks 1,309 comparison margins for the fixed-width variance factor at eleven caps from 3 to 256 and $m=2$ through $15$. It also checks the two-slot case at cap two.
- **rank_check.py** checks 380 calibration pairs at $2\le q\le20$, $1\le m\le20$, and computes the scaled four-level Jacobian determinant. It verifies 512 strict averaging inequalities. It certifies all 980 signed comparisons at $q=2$ with one or two equal tail atoms, $2\le m\le8$, on the full interval $[7/10,7/8]$. It encloses the leading rank correction and checks twelve tail sizes up to 65,536.
- **resume_test.py** recreates all sixteen subsets of three representative records and their CSV in memory, including a missing CSV. It also tests that existing corruption stops the run before a missing case is written.
- **figures.py** compares 101 window evaluations, the peak marker, twelve tail ratios, 28 plotted budget coordinates, eight printed rows and six fixed-width constants with their defining formulas and the verified study. Decimal logarithms are used only for the chart display.

The paper proves the general bounds. The numerical proof records cover the *worst raw second moment* without a rank limit and the corresponding sufficient budgets. Rank-specific risks at cap two have separate scalar formulas in the paper. In that case the worst spectrum at finite rank has one large atom and an equal tail. The logarithm of the ratio of limiting to rank-limited second moments is proportional to $(k/2)/(n-1)^2$ to leading order as $n$ increases.

## Lean proof for the direct second moment

The Lean development uses finite lists of nonnegative eigenvalues with sum one. It allows arbitrary finite list lengths and zero entries. Its variables $m,q$ are natural numbers, with $k=2m$ slots, $m\ge1$ and $q\ge2$. Each row is an ordered pair of endpoint counts $(a,b)$, with $q-a-b$ additional zeros at the origin.

### Which quantities are compared?

On $[-1,1]$ put

$$
 w_{ab}(x)=(x^2)^{q-a-b}(1-x)^{2a}(1+x)^{2b},
 \qquad M_{ab}=\max_{[-1,1]}w_{ab}.
$$

Then $M_{ab}$ is a **squared** norm. In the source, `w` and `peak` are the row function and this exact continuous maximum. A table `T : Table m q` has $2m$ rows with $m$ copies of each endpoint in total. The product of all row functions is the same for every table. Its maximum is $S=p^{2m}$, where $p=(1-1/q)^{q-1}/q$. This is `normScale`. For a spectrum $s=(\lambda_i)$ write

$$
 L_s(w)=\sum_i\lambda_iw(\lambda_i).
$$

The formal definitions of the two costs are

$$
 A_T=\frac{\prod M_{ab}}{S},\qquad
 W_T(s)=\frac{\prod M_{ab}L_s(w_{ab})}{S^2}.
$$

Here $A_T=K_T^2$ is `multiplier` and $W_T$ is `raw`. The products include repetitions. In a direct cycle experiment with success probability $\prod_{(a,b)\in T}(L_s(w_{ab})/M_{ab})$ and payoff $\pm A_T$ on success and zero otherwise, $W_T$ is the raw second moment.

### What Lean checks

The source contains 164 proved theorems. The table selects the statements connecting the allocation and spectral arguments.

| Theme | Declarations in `SpectralWindow.lean` | Scope |
|---|---|---|
| Continuous peaks | `row_max`, `peak_pair`, `scale_peak`, `inventory`, `exact_response` | The extrema over the whole interval, the paired row peak and the common polynomial identity. |
| Forced threshold | `discrepancy_origin`, `feasible_iff`, `forced`, `separate_exists`, `paired_allowed` | A common radius below $1/2$ is impossible, radii in $[1/2,1)$ force separate rows, and radii at least one allow paired rows. |
| Cost | `best_multiplier`, `optimalA_formula`, `price_margin` | Exact optimal squared multiplier and the penalty for missing a paired row. |
| Spectra | `separate_minimax`, `paired_minimax`, `q2_optimum`, `q2_nonattainment` | Binary extremizers in the separated regime, and for paired rows when $q\ge3$. For paired rows at $q=2$ the supremum is approached by finite spectra of increasing size and is never attained. |
| Common witness | `direct_moment`, `common_witness`, `test_convergence`, `common_lower`, `paired_sup` | Algebraic identity for the raw moment, one common test for all tables, the quantitative penalty and the paired supremum. |
| Randomization | `mix_penalty`, `raw_minimax` | Every state-independent finite mixture has a worst raw moment at least the paired value multiplied by its average penalty. The paired minimum is attained exactly by mixtures whose positive-probability tables are all paired. |
| Sharp constant | `peak_comparison_cost`, `finite_sharp_bound`, `sharp_base` | A four-slot competitor achieves a ratio at most $16(q/(q-2))^6$ in both comparisons for every $q\ge8$. No larger universal base works for the penalty. |

A **paired** table has $m$ rows $11$ and $m$ rows $00$, where $11$ means $(1,1)$. A **separated** table has $m$ rows $10$ and $m$ rows $01$. If $r$ counts how many rows of type $11$ are missing relative to this paired table, the penalty is $4^r$. Both $r$ and the separate origin count discrepancy are computed from table entries. The lower bounds hold before imposing any additional radius restriction.

For $q=2$ the limiting spectrum is represented by a number $x$ and a sequence of genuine spectra of increasing size with eigenvalue $x$ and $n+1$ equal tail entries $(1-x)/(n+1)$. The limit is taken for every table along this same sequence. The limit functional is not a finite spectrum. Finite mixtures use one probability distribution across all dimensions.

The formal proof starts at the table model and the stated formula for the direct statistic. It does not derive the cycle probabilities from a circuit, prove that all polynomial factorizations are obtained from the table model, or address arbitrary scores or adaptive trials. Variance, statistical identifiability and sample complexity are outside its scope.

### Reproducing the checks

Use Lean 4.19.0 with the project's Mathlib environment on `LEAN_PATH`, or an existing Lake project with Mathlib v4.19.0. In the latter case run `lake env lean` in place of `lean`. From this directory, use a shell with Python 3.12 and run

```sh
cd lean
set -e
lean -j 1 SpectralWindow.lean > SpectralWindow.log 2>&1
python3 -BSO verify.py
python3 -BSO check_window.py
```

The Lean command must exit successfully. `verify.py` checks that every top-level theorem is covered by a dependency query in source order, rejects unsupported commands and checks the compiler output against the three standard dependencies `propext`, `Classical.choice` and `Quot.sound`. The Python audit supplements checking in Lean.

The separate calculation `check_window.py` uses exact rational arithmetic, including rational probes rounded downward from an algebraic stationary point. It checks 6,541 row bounds, 843 unordered tables and 2,529 direct moment comparisons. It also tests the power-sum inequality at degree two and prints the lower bound 16 and explicit upper bounds for the four-slot example. The finite checks are a reproducible illustration of the general proof.
