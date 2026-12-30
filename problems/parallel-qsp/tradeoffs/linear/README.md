# Exact approximation costs for linear factors in parallel quantum signal processing

How much does a uniform error tolerance reduce the product of the factor norms? This package answers the question at **every width $k\ge2$ when each slot has degree at most one**.

The target is a real polynomial of degree $2k$, nonnegative on the whole real line and of norm one on $[-1,1]$. A response $S=\prod_j|F_j|^2$ must approximate the target within an absolute tolerance $\delta$ on this interval. Its cost $K$ is the product of the maximum magnitudes of the linear factors on the interval.

**For $0\le\delta<1/2$ the unique worst target is $T_k^2$**, where $T_k(\cos\theta)=\cos(k\theta)$. Its unique optimal response as a polynomial is

$$
 S_0=\delta+(1-2\delta)T_k^2.
$$

This rule raises the minima to $\delta$ and lowers the maxima to $1-\delta$. For an arbitrary allowed target $R$, replacing $T_k^2$ by $R$ in the same formula always achieves the worst-case bound. It need not give the individual optimum at $R$. For $1/2\le\delta\le1$ a constant response of $1-\delta$ achieves minimum cost $\sqrt{1-\delta}$ for every target.

## Check a concrete factorization

Use Python 3.12 and the standard library. Run from this directory or from `anc/` in the extracted source archive. The `-BSO` flags suppress bytecode writes and disable site packages and assertions. All verification checks stay active.

~~~sh
python3 -BSO software/verify.py cases/k05-fifth.json --width 5 --error 1/5
~~~

The example has five slots. The rational implementation targets $T_5^2$ and has a certified uniform error at most $0.1999999999999887$.

| Quantity | Lower | Upper |
|---|---:|---:|
| Optimal product of norms | 121.315952239820 | 121.315952239821 |
| Product for the supplied rational local filters | 121.315952239822 | 121.315952239823 |

The first interval concerns the exact formula. The second is the cost of specific rounded rows stored in [the certificate](cases/k05-fifth.json). Both costs are products of amplitude norms. Their squares scale a direct signed joint-success payoff. A large product of norms by itself establishes no lower bound on the number of quantum measurements.

To generate a fresh instance, provide an unused file name.

~~~sh
python3 -BSO software/make.py demo.json --width 7 --error 0.02
python3 -BSO software/verify.py demo.json --width 7 --error 1/50
~~~

The generator validates its record before writing and reads the saved bytes back. Existing files are never overwritten. The verifier imports no generator code. Supply `--width` and `--error` when the certificate must match particular requested parameters. If omitted, the verifier checks and reports the parameters in the file.

### Use the coefficients

In a rational record let $U=2^{\text{bits}}$. A triple $[a,b,d]$ in `filter.rows` specifies the local amplitude and the associated local probability

$$
 P(x)=\frac{a x+b+i d}{U},
 \qquad p(x)=\frac{(a x+b)^2+d^2}{U^2}.
$$

The stored `filter.gain` divided by $U$ gives the gain $G$. The implemented response is $G\prod_j p_j(x)$. Keep the gain separate in a measurement implementation. To get the direct mathematical factorization, multiply one amplitude by $\sqrt G$. The theorem controls the rational local coefficients and rational gain. This final scalar square root need not be rational.

For an exact evaluation at one rational point, the following example reconstructs the whole product and checks the reported error bound. It uses the independent checker first.

~~~sh
python3 -BSO - <<'PY'
from fractions import Fraction as F
import sys
sys.path.insert(0, "software")
from verify import check, read

record = read("cases/k05-fifth.json")
report = check(record, 5, F(1, 5))
U = 1 << record["bits"]
x = F(1, 3)
value = F(record["filter"]["gain"], U)
for a, b, d in record["filter"]["rows"]:
    prob = ((a*x + b)**2 + d*d) / (U*U)
    value *= prob
target = (16*x**5 - 20*x**3 + 5*x)**2
if abs(value - target) > report["error_bound"]:
    raise ArithmeticError("unexpected evaluation")
print(f"response {float(value):.12f}, target {float(target):.12f}")
PY
~~~

At zero error the certificate gives algebraic roots and cost bounds. It makes no claim that coefficients rounded to a finite grid give an exact response. At errors at least one half the record gives the exact rational pair for the constant response.

## Recover the tolerance from a budget

If the maximum allowed product of norms is $M$, what is the smallest error $\delta_M(k)$ sufficient for every target? The gap from $1/2$ can be too small to represent by ordinary floating-point subtraction. The script reports this gap directly. It reuses the certified cosine brackets from **any** record at the chosen width with error below one half.

~~~sh
python3 -BSO software/budget.py cases/k16-exact.json --width 16 --budget 1
~~~

At width 16 and budget one this gives

$$
 2.30468282780\,10^{-57}\le \tfrac12-\delta_1(16)
       \le 2.30468282781\,10^{-57}.
$$

At width 32 the same difference lies between $3.10544898530\,10^{-133}$ and $3.10544898531\,10^{-133}$. For fixed $M>1/\sqrt 2$ its leading equivalent is $(a/k)^{2k}$ with $a=(\pi/4)\log(\sqrt 2 M)$. The paper also gives the first correction, which depends on parity. For small budgets $M\le1/\sqrt2$ the answer is exactly $\delta_M=1-M^2$ and the reported gap can be negative. If $M$ is already sufficient at zero tolerance, the gap is $1/2$. The verifier uses monotone rational bounds and up to 96 bisection bits for the inverse coordinate. A bracket can include zero or an endpoint if the requested budget lies very near a transition.

## What is proved and what is computed

Put $c=1-2\delta$, $\beta=\operatorname{arcosh}(1/c)/(2k)$ and $\theta_j=(2j-1)\pi/(2k)$. The exact finite-width answer for $\delta<1/2$ is

$$
 \mathcal K_\delta(k)=2^{k-1}\sqrt c \prod_{j=1}^k
                              (\cosh\beta+|\cos\theta_j|).
$$

For fixed positive tolerance below $1/2$ the exponential base is still approximately $3.209912$. The uniform asymptotic formula and the sharp parity-dependent remainder in the paper also cover tolerances approaching $1/2$ with $k$. In the scaling regime $k(c/2)^{1/(2k)}\to a<\infty$, the cost tends to $2^{-1/2}\exp(4a/\pi)$.

The proof of the minimum at the Chebyshev target uses an integral on the imaginary axis. A pair of roots lands on that axis at odd widths, and the proof separates out the resulting logarithmic singularity. The matching upper proof perturbs critical points of real polynomials bounded below by $\delta$ on the real line and above by $1-\delta$ on the interval. It treats repeated roots, missing degrees and imaginary-axis ties explicitly. The asymptotic analysis uses an exact integral for the difference between the log product and its main term.

The code specializes to the extremal family. It evaluates the exact optimum and supplies a rational near-minimizer at positive error. It does not find the optimal approximation to an arbitrary supplied polynomial.

### Certificate verification

The scalar $u=\exp(-\beta)$ is the unique root in $[0,1]$ of $c(1+u^{4k})=2u^{2k}$. With $D_j=1+u^2+2u|\cos\theta_j|$ the squared cost is

$$
 \mathcal K_\delta(k)^2=\frac{\prod_j D_j^2}{2(1+u^{4k})}.
$$

- The record stores width, reduced error fraction and dyadic cells for $u$ and all positive Chebyshev roots. Each cell integer $j$ represents $[j,j+1]/U$, clipped at one for the upper endpoint of $u$. The verifier uses integer recurrence signs, ordering, root count, parity and monotonicity. The field `gain64` encloses the optimum **squared** cost as a pair of integers divided by $2^{64}$.
- At positive error below $1/2$ the generator reserves a small part of the tolerance for rounding. The verifier directly checks the resulting stored coefficients. It proves each squared local norm by the larger endpoint value and verifies the actual cost and gain. The squared cost and $G$ lie between the exact optimum squared and that number times $1+2^{-40}$.
- The error check substitutes $x=(z+z^{-1})/2$ and multiplies the five-term Laurent polynomials of the squared moduli by integer convolution. It subtracts $(z^{2k}+2+z^{-2k})/4$ and sums the absolute values of the remaining coefficients. This bounds the error at every point in the interval. No sampling of a grid is used for this conclusion.

The sample generator uses decimal arithmetic for initial guesses only. Every proposed cell must pass integer sign checks. To avoid loss of precision at tiny tolerances the identity $1-c^2=4\delta(1-\delta)$ is evaluated in rational arithmetic before taking the decimal square root. The checker uses integers and rational numbers throughout. The reported finite error bound controls the response, without assessing imperfect signal encoding, phase synthesis, or physical device noise.

## Reproduce the study

The [CSV summary](cases/values.csv) contains 26 records. The first 24 cover widths 3, 4, 5, 8, 16 and 32 at exact, one-fifth, $0.49$, and moving tolerances. The latter use $u=1/k$. Two additional records check the constant regime. Each cost bound rounds outwards to twelve decimal places. Preserve the large entries as text if your spreadsheet has a precision limit.

~~~sh
python3 -BSO software/study.py cases
python3 -BSO software/study.py rebuilt --generate
python3 -BSO software/study.py rebuilt --resume
~~~

The default verifies the expected set of files and all CSV entries. Generation requires a new directory. Resumption rechecks each completed certificate and compares an existing summary with the reconstructed table before filling gaps. Use a single writer. An interruption during a write can leave a partial record. A damaged record is rejected and requires a fresh path or recovery from a verified copy.

~~~sh
python3 -BSO software/tests.py
python3 -BSO software/robustness.py
python3 -BSO software/expansion.py
python3 -BSO software/figures.py
~~~

- [tests.py](software/tests.py) rejects 74 altered records or mismatched bindings, checks algebraic zero-error cases at all 63 supported widths and performs 126 direct rational evaluations as supplementary controls.
- [robustness.py](software/robustness.py) checks tiny errors through $2^{-1599}$, 64 budget and crossing comparisons, eight resume states and two preflight failures. It also tests exact API input and rejection before publication.
- [expansion.py](software/expansion.py) gives rational enclosures of the normalized parity correction at twelve parameters. It uses series bounds for the logarithm, $\pi$ and the inverse tangent integral. The proof for every width and tolerance is analytic.
- [figures.py](software/figures.py) compares all 24 rounded cost cells, six inverse gaps and the illustrative five-slot calculation with the certificates. It also checks the displayed plot coordinates against the formulas using elementary floating-point functions. Run with the accompanying TeX sources. Those checks are for presentation only.

### Supported inputs

The mathematics covers all widths $k\ge2$. The demonstration software supports integer widths 2 through 64 and exact errors in $[0,1]$. The CLI accepts nonnegative integers, decimals or fractions with at most 1,024 characters for the error, with reduced denominator at most 1,600 bits. The generator's Python interface accepts an integer, `Fraction` or exact string. It rejects binary floats. The inverse budget CLI accepts up to 256 characters. The checker limits certificate input to 512 KiB and integer tokens to 800 characters, and bounds the dyadic precision parameter by 2,000 bits. Deep, malformed, or out-of-range records can be rejected. A failed numerical guess produces no certified result.

### Typesetting and scope

Compile `linear.tex` three times with pdfLaTeX, without shell escape. The plots are vector graphics built from local TikZ inputs. In the source archive the paper sources are at the root and this guide, the certificates and code are under `anc/`. No online assets or external data are required.

The optimality proof, uniform expansion and rational rounding theorem are analytic. The programs independently check finite calculations. This package does not claim a Lean verification or a result for larger degree caps.
