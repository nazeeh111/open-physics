# Sharp approximation thresholds with extra linear factors

[Read the paper](spares.pdf) · [LaTeX source, examples and software](arxiv/spares.tar.gz)

How much does one extra parallel slot help? For the degree-four response $(2x^2-1)^2$ and absolute error $1/4$, two slots require signed weight $4.75$. Three reduce it to about $3.492915$. The result concerns **total absolute weight in a signed expansion**. It does not give a lower bound for general quantum circuits or measurements.

Each term of an expansion uses at most $k+s$ normalized factors $|a x+b|^2$. The target has degree $2k$, is nonnegative on the real line and has maximum one on $[-1,1]$. The error is uniform on that interval. Only the target has global sign and normalization requirements. The approximating sum is allowed to have either sign.

## Main results

For fixed $s$, there are $s$ thresholds strictly between zero and one half. A tolerance $\delta$ below one half reaches level $m$ if it meets exactly $m$ of those thresholds. For fixed $s,\delta$ the worst minimum signed weight has order

$$
 (3+2\sqrt2)^k k^{-m/2}.
$$

For one spare slot the threshold is $(3-2\sqrt2)/2\approx0.0857864$. The new power takes effect at equality. For $s=o(k)$ the exponential base survives at every fixed tolerance below one half.

- Sections 1–4 determine the exact leading constant for fixed tolerance. The lower example is $T_k^2$, the square of the Chebyshev polynomial. The upper bound for arbitrary targets requires at most one nonmonomial factor per term.
- Sections 5–6 prove finite estimates and a uniform leading equivalent for the excess weight above $1/2$. Two neighboring Gaussian derivatives describe the transition between powers. The proof at the last threshold uses a signed measure and interpolation at the Chebyshev extrema.
- Section 7 gives exact finite comparisons. The optimum at $T_k^2$ has an initial interval determined by an integer median, a computable left derivative at error $1/2$, and a complete formula for $k=2$, $s=1$. The initial interval ends at $1/12$ in this example. This finite breakpoint can differ from its large-width limit.
- Section 8 explains the computations. Comparing the finite Chebyshev and non-Chebyshev benchmarks does not establish the exact worst target at fixed positive slack.

## Solve a finite instance

Use Python 3.12 and the standard library in this directory, or under `anc/` in the extracted archive. The verifier imports no solver and works with assertions disabled. Run from a writable directory and choose a fresh output file.

~~~sh
python3 -BSO software/solve.py response.json --k 2 --spares 1 --error 1/4 --bits 30
python3 -BSO software/verify.py response.json --k 2 --spares 1 --error 1/4 --relative 1/1073741824
~~~

The default input is $T_k(x)^2$. The record contains the signed coefficients of powers $1,y,\ldots,y^{k+s}$ with $y=x^2$, and a separate list of dual points and signed masses. Thus the returned factors are just copies of $x$ or $1$. The upper bound covers all $0\le y\le1$ by Bernstein subdivision. The lower bound uses moment inequalities checked by exact rational arithmetic. It applies even to signed sums using complex affine factors.

To solve for another even target give the two commands the same `--target` argument. The input is a JSON array of exactly $k+1$ canonical rational strings in increasing powers of $y$. For example `["0","0","16","-32","16"]` represents the normalized window $16x^4(1-x^2)^2$.

~~~sh
python3 -BSO software/solve.py window-answer.json --k 4 --spares 1 --error 1/100 --target cases/window.json
python3 -BSO software/verify.py window-answer.json --k 4 --spares 1 --error 1/100 --target cases/window.json
~~~

For custom inputs, the verifier proves the stated approximation and weight interval. It does not infer global nonnegativity or normalization. If the target file is missing from the command, verification uses the default Chebyshev target. The data file and the request are both needed to interpret a certificate.

A power coefficient of zero means the corresponding term is omitted. The reported weight is the sum of absolute coefficients. With a common linear functional and a unit-bounded statistic available per term, sampling by absolute weight gives a variance bound equal to the square of this weight. Changing the number of slots in a physical trace protocol can also change the functional, so a comparison at fixed scalar response alone does not settle circuit resources.

## Explore thresholds and endpoint formulas

~~~sh
python3 -BSO software/threshold.py 2 --error 1/5 --bits 48
python3 -BSO software/first.py 2 1 --error 1/20
python3 -BSO software/slope.py 2 1
~~~

The first command reports the large-width level and dyadic endpoints for the disk interpolation thresholds. It uses fraction-free elimination in $\mathbb Q(\sqrt2)$. The second gives the first **finite** breakpoint and the exact optimal weight for that particular target inside the initial interval. The last computes the coefficient of $1/2-\delta$ in the expansion at the other endpoint. The values in this example are $1/12$, $29/4$ and $35/3$, respectively, for the last two commands.

## Reproduce the study

~~~sh
python3 -BSO software/study.py
python3 -BSO software/tests.py
python3 -BSO software/figures.py
python3 -BSO software/study.py --make regenerated
~~~

The first run rechecks all 42 stored certificates against [the table of bounds](cases/results.csv), each to relative gap at most $2^{-30}$. The tests exercise the exact formulas and 38 negative cases. The figure checks recompute all 401 plotted coordinates, 20 rounded table entries, and two finite endpoint results. Plotting uses floating point. All interval and weight comparisons in the independent certificate verifier use integers and rational arithmetic.

The final command generates a separate study directory. Repeating it with the same directory resumes a partial run by checking each existing record and solving only the missing cases. Remove an incomplete file from your own new output directory before retrying that record. The original examples are never overwritten.

## Limits and build

The finite examples support $1\le k\le32$ and $0\le s\le16$. The solver accepts 1 to 38 requested relative bits and uses at most 600 pivots by default. A cycle, a size limit or an inconclusive error check can stop the search without a certificate. The verifier accepts JSON up to one million bytes and at most 112 subdivision levels. The custom input coefficients have at most 256 bits per numerator and denominator, with a common denominator of at most 512 bits. Local use on trusted inputs is intended. The threshold program supports up to 24 spare slots. The first-interval program accepts $k$ through 8192 and $s$ through 256. The slope calculation enumerates at most 30,000 sets of zero positions, with $k\le64$ and $s\le5$.

Compile `spares.tex` three times with pdfLaTeX and shell escape disabled. The archive has all TeX sources at its root. From the checkout, `python3 -BSO build.py --write` builds both versions in clean directories, checks the archive and compares their PDF bytes. `python3 -BSO build.py --match` compares a fresh build against the distributed PDF on the same TeX installation. This package contains no Lean formalization.
