# Signed sums of products of linear squares

This package accompanies the article of the same title. It contains a solver, an independent certificate checker, 33 reproducible examples and the arithmetic behind both figures.

## The two costs

A slot returns $|ax+b|^2$ with $|ax+b|\le1$ on $[-1,1]$. A word multiplies $k$ normalized slot responses. A signed sum represents a polynomial by adding such words with real weights. Its cost is the sum of the absolute weights.

The full model allows complex coefficients in every slot. The solver uses a smaller family. Each term has the form

$$
w x^{2m-2}(ax+b)^2,\qquad 1\le m\le k,\qquad a,b\in\mathbb R,\qquad |a|+|b|=1 .
$$

Thus $m-1$ slots use the factor $x$, one uses $ax+b$ and all remaining slots use the constant one. Every admissible input can meet the sharp worst-case guarantee with this smaller family. For an individual input, unrestricted products can be cheaper. At width two, $(1+x)^4/16$ is one word of unit cost, while the restricted minimum is $1/2+\sqrt5/4$.

For a target $R$ and tolerance $\delta<1/2$, the solver represents $S=\delta+(1-2\delta)R$. At larger tolerances up to one it represents the constant $1-\delta$. The dual certificate measures optimality for this **specified response and restricted family**. It does not generally prove that $S$ is the cheapest response within the tolerance band.

The polynomial cost can provide a sufficient range bound for a sampling rule with suitable normalized estimators. This package builds algebraic identities. It makes no circuit implementation or minimum sample-count claim.

## Quick checks

Use Python 3.12 with its standard library. Run commands from the folder containing **software** and **cases**. For the submission source archive this is the **anc** directory. The scripts work under optimized Python and do not require environment packages.

~~~sh
python3 -BSO software/verify.py cases/shift-08.json
python3 -BSO software/study.py cases
python3 -BSO software/tests.py
python3 -BSO software/interpolation.py
python3 -BSO software/figures.py
~~~

The [checker](software/verify.py) accepts a certificate without importing the optimizer. A zero exit status means all advertised inequalities were checked. The first example encloses the restricted optimum for $T_8((4x+1)/5)^2$ between 56324.660715163125 and 56324.660715163126. Its certified unrestricted lower bound is 55806.317397508154 rounded down. The interval concerns an exact identity for the polynomial, with no grid sampling.

[The summary](cases/summary.csv) contains outward-rounded lower and upper endpoints, the cost of separate odd-monomial polarization rounded up, two full-model lower bounds and the worst target cost rounded up. The two full-model columns concern the prescribed response and the whole tolerance band, respectively. The in-memory checks use exact fractions before formatting.

## A new certificate

Start with fresh file names. Both commands below refuse to replace their outputs.

~~~sh
python3 -BSO - <<'PY'
from pathlib import Path
with Path("request.json").open("x", encoding="ascii") as out:
    out.write('{"coefficients":["1/16","1/4","3/8","1/4","1/16"],"error":"0"}\n')
PY
python3 -BSO software/solve.py request.json example.json
python3 -BSO software/verify.py example.json --request request.json
~~~

The optional external request checks the input independently of the one embedded in the certificate. Without it, the checker reports on the embedded request.

Give the coefficients in increasing powers of $x$, including every zero. The list length is $2k+1$. All rational data are strings in reduced form with a positive denominator, such as **0**, **-7** and **2/5**. Integers have no denominator. Decimal or floating-point inputs and repeated JSON keys are rejected. The current implementation accepts $2\le k\le64$, an exact degree-$2k$ target globally nonnegative on the real line with maximum one on the interval, and $0\le\delta\le1$. Request numerators and denominators have at most 512 bits. A certificate rational has at most 8192 bits in each part and 5200 characters. Each file is limited to 4,000,000 bytes.

The [solver](software/solve.py) checks every record before the exclusive write and checks it again after reading it back. Its fixed precision, iteration cap and size limits can cause a refusal. These limits apply to this implementation. The paper proves the restricted construction at arbitrary width. A failed search is not a lower bound or an infeasibility certificate.

## Reading and applying a record

The scheme is **signed-linear-v1**. The record contains the request, a list of at most $4k$ terms, and the dual evaluations on the monomials $1,x,\ldots,x^{2k}$. Each term is **[m, w, a, b]** with an integer index and three rational strings in the order used in the formula above.

For example, evaluate a certified signed sum exactly at a rational argument as follows.

~~~sh
python3 -BSO - <<'PY'
import sys
from fractions import Fraction as Q
sys.path.insert(0, "software")
import verify
doc = verify.read("cases/shift-08.json")
verify.check(doc)
x = Q(2, 5)
value = sum(Q(w)*x**(2*m-2)*(Q(a)*x+Q(b))**2 for m,w,a,b in doc["terms"])
target = sum(Q(c)*x**j for j,c in enumerate(doc["request"]["coefficients"]))
if value != target:
    raise ArithmeticError("response differs from the target")
print(value)
PY
~~~

This input has zero error. For positive error compare with $S$ as specified above. Near cancellation can be severe. Use exact fractions or reliably bounded arithmetic to reproduce the identity.

## How the solver and checker differ

1. The checker tests the input by square-free decomposition and Sturm counts. Global nonnegativity follows from the leading sign and absence of real roots of odd multiplicity. On the interval it checks the sign of $1-R$ at an interior nonzero sample, excludes odd-multiplicity roots in the open interval, and checks the endpoints. A root of $1-R$ on the closed interval certifies normalization.
2. For an even response the solver simply uses the monomials. Otherwise it follows a logarithmic barrier for the dual constraints. With $y_j$ the evaluation of $x^{2j}$ and $z_m$ the excess of the odd evaluation over one, the two determinants in block $m$ are $(1\pm y_{m-1})(1\pm y_m)-z_m^2$. The odd evaluation takes the sign of the corresponding coefficient. Each Newton system has only three upper bands including the diagonal. The code uses 104 decimal digits. It proposes the split in Section 5 from the inverse matrices of the two barriers. The split is rounded and then adjusted exactly so that neighboring terms add to the requested coefficient.
3. For every two-by-two block, an integer square root gives an outward bound on its radical. Section 5 turns the resulting rational matrices into normalized real words. A separate inward rounding gives a candidate dual certificate. The final proof of feasibility is the exact quadratic test and does not depend on numerical convergence.
4. The checker reconstructs every power coefficient and checks $|a|+|b|=1$ for each term. The resulting exact identity and the input bounds imply the uniform error on the entire interval. It verifies both dual signs, the objective $V$, and the total absolute weight $U$. Acceptance requires $0\le V\le U\le(1+2^{-40})V$. In particular a zero response must have zero total weight.
5. Lower bounds in the full model use coefficient length and $|S(i)|+|\Im S(i)|$ at the prescribed response. They use $1-\delta$, the real part at $i$, and the center-corrected witness of Section 2 over the entire tolerance band. At zero tolerance the checker can use all these bounds together. The restricted lower endpoint shown in the summary also incorporates any stronger applicable lower bound. No claim of unrestricted optimality follows merely from the restricted dual.

## Rebuild or resume the study

The solver and verifier do not use random inputs. Generate records into a directory that does not yet exist. The first command is sufficient for an uninterrupted run.

~~~sh
python3 -BSOu software/study.py fresh --generate
python3 -BSOu software/study.py fresh --resume
python3 -BSO software/study.py fresh
~~~

Use a single writer. The unit of recovery is a completed file. Resume validates every existing record before adding a missing record. If an old summary exists, it also verifies that summary against the entire completed set before any write. Invalid or truncated records stop the run and are preserved. A new directory remains available as an alternative. The supplied cases need no regeneration to be checked.

The [case definitions](software/study.py) cover Chebyshev squares, powers of an affine factor, shifted Chebyshev squares, a Chebyshev square multiplied by one affine square, and spectral windows. They include zero, positive, half and unit tolerances. The [regression tests](software/tests.py) exercise sign and endpoint cases, exact block decompositions, independent binomial evaluations, malformed inputs, mismatches and interrupted suites. The [interpolation diagnostics](software/interpolation.py) use binomial moments of the Lobatto nodes to test the two interpolation formulas at widths 2 through 64. The [figure checks](software/figures.py) isolate Chebyshev zeros by rational sign changes, bound logarithms by a rational series, check all plotted values, the load diagram, the table and the two sufficient trial counts. These finite checks complement the proofs.

## Typesetting

From the folder containing **signedcost.tex**, run the following command three times with a TeX installation providing the AMS, Latin Modern, geometry, microtype, TikZ, booktabs and hyperref packages.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error signedcost.tex
~~~

No external images, shell commands during typesetting, network calls or bibliography processor are needed.
