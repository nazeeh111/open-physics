# Distant zeros and endpoint clearance in balanced polynomial factorization

[Read the paper](compression.pdf) · [Download the LaTeX source, examples and checks](arxiv/compression.tar.gz)

Split a complex polynomial $P$ into two factors $A,B$ whose degrees differ by at most one. Write $K_2(P)$ for the **least** value of $\|A\|\|B\|/\|P\|$, with uniform norms on $[-1,1]$. The ratio is one when the factors reach their maxima together.

## How much do faraway zeros matter?

For every occurrence of a zero $z$ count $(1+|z|)^{-2}$, and add one to the total. Call the result $M$. Write $m$ for the number of occurrences with $|z|\le12$. Let $\sigma$ be the distance to the nearer endpoint, minimized over all zeros and capped at one. Set $1/0=+\infty$. The paper proves two bounds with absolute constants.

$$
   K_2(P)\le C M^{1-c},\qquad K_2(P)\le C(2+m)^C[M\min(M,1/\sigma)]^{1/4},\quad c>0.
$$

Both estimates are independent of the degree once these counts are fixed. The first uses the [balanced signing construction](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/saving/saving.pdf) with a smaller polynomial. The second is proved separately by comparing positive and signed logarithmic potentials. Section 1 gives refinements when contributions of distant roots cancel.

For $R\ge13$ and fixed $s\ge1$, the worst cost for degree $n$ with at most $s$ zeros of modulus less than $R$ is comparable to $\sqrt{1+n/R^2}$. The constants may depend on $s$. A single nearby zero already suffices for the lower bound. The [earlier one-exception law](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/distance/distance.pdf) includes the dependence on how close that zero can be to the endpoints. The [sparse-root result](https://github.com/nazeeh111/open-physics/blob/6e23544017706444ecb91cfce7d8b51d19e23f2f/problems/parallel-qsp/tradeoffs/duality/duality.pdf) permits a shrinking distance cutoff. Here the prefactor is bounded for any fixed number of nearby zeros at the stated cutoff. If every zero stays a fixed positive distance from both ends, the worst cost has order $(1+n/R^4)^{1/4}$. Section 5 proves a stronger result based on fourth inverse moments and cancellation of the higher terms of the distant log modulus.

## Many parallel factors

The [winding-number theorem](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/paper/circles.pdf) already establishes the sharp two-factor exponent in $M$. Specifically, $K_2(P)\le C_\epsilon M^{1/2+\epsilon}$ for every $\epsilon>0$. The first estimate above is useful when the smaller disk count in Section 1 benefits from cancellations. Whether a uniform constant suffices at the exact half power remains open.

Section 7 tracks the effective counts along a partition tree. For $k$ factors put $A=1+M/k$, let $\nu$ count the ones in the binary expansion of $k$ and balance all degrees within one. For some absolute $c>0$ and every $\epsilon>0$ we have

$$
 K_k(P)\le C_\epsilon^k A^{(k-\nu)(1/2+\epsilon)+(\nu-1)(1-c)}.
$$

In particular the upper power in $A$ is $(1/2+o(1))k$ when $k$ and $A$ both tend to infinity at any relative rate. This gives a refinement in effective count of the corresponding degree estimate. No new exponent in the total degree is claimed.

## A sharp small-budget law

Set $U=M-1$. At degree $n=kq$, the worst natural log of the cost over lists with $U\le u$ has order $k\log(1+\sqrt{u/k})$, uniformly for $0<u\le n$. For $0<u\le k/169$, Section 8 gives a sharper estimate,

$$
 \sup_{U\le u}\log K_k(P)=c_{k,q}\sqrt{ku}+O(u),\qquad
 c_{k,q}=\max_{1\le a\le\lfloor k/2\rfloor}
 2(1-a/k)\sqrt{\frac{a/k}{1-a/n}}.
$$

At fixed $k,q$ and sufficiently small $u$, the maximizing root list is unique up to reflection. It has just two real locations, and Section 8.3 gives the second term of the expansion. The proof does not give a numerical threshold. If $k$ and $q$ both grow, $c_{k,q}$ tends to $4/(3\sqrt3)$. In the regime $u/k\to0$, the allocation below has this sharp worst-case guarantee. It can miss the best split on an individual input.

With two factors and the same relaxed cap $n-m$, where $1\le m\le n/2$, the worst log cost under $U\le u$ is $2m\sqrt{u}/\sqrt{n(n-1)}+O(u)$ for $0<u<1/169$. This determines the leading term at fixed degrees. For $\alpha=m/n$, Section 8.5 gives the sharp order $\alpha\sqrt u+(\alpha u)^{2/3}$ of the same log cost, uniformly even as the cap approaches $n$. The first term alone can miss the order when $\alpha\ll\sqrt u$.

## Factor a supplied list and verify the result

Use Python 3.10 or newer with the standard library. Run the programs here or under **anc/** in the unpacked archive.

~~~sh
python3 -BSO software/balance.py cases/slopes.json > answer.json
python3 -BSO software/check_balance.py cases/slopes.json answer.json
python3 -BSO software/test_balance.py
~~~

A JSON input contains the width **k** and a list **roots**. Each entry is a triple $[a,b,m]$ for $m$ occurrences of $a+i\sqrt b$, with $b\ge0$. Individual conjugations give the same interval moduli. Use integers or exact rational strings such as **"-2/7"** for coordinates. Multiplicities are positive integers and the degree must be divisible by $k\ge2$. This input produces two factors of degree three.

~~~json
{"k": 2, "roots": [[-34, 0, 2], ["41/2", "7/4", 3], [0, 0, 1]]}
~~~

For $|z|>12$ assign slope $-\Re z/(|z|^2+|\Re z|)$, and use zero for remaining roots. Sort decreasingly and take a row of $k$ entries at a time. Allocate them in order to factors of increasing current slope sum. This is the assignment step of the [Coffman–Sethi LD rule](https://doi.org/10.1007/BF00263740), described on [page 3 of Ravi and Tunçel](https://arxiv.org/pdf/1505.01005#page=3). The program processes identical complete rows in bulk.

The **allocation** matrix has one row per factor and one column per input entry. Row sums give the equal degree. Column sums certify the product identity. Log bounds are pairs of integers in units of $2^{-p}$ where **log_bits** gives $p$. The first entry in **norm_indices** identifies the proof for the entire monic polynomial, followed by the factors. Identical factors may reuse a proof. The interval for **log_cost** has width at most $2^{-48}$.

The verifier checks each lower witness and covers the full interval by consecutive pieces of lengths $2^{1-d}$ for the listed **depths** $d$. A quadratic log majorant on each piece bounds the entire modulus. Section 9.5 gives the derivation. The default cap is 4,096 pieces per distinct norm. Increase **--limit** to allow more subdivisions. The program stops without a certificate if the cap is reached before the accuracy target. Use trusted input sizes. Very large integers may exceed the local decimal conversion limit.

| Input | Width and degree per factor | Result |
|---|---|---|
| [Mixed complex slopes](cases/slopes.json) | $3\times4$ | Cost one. Exactly 184 of 5,775 unlabeled partitions of the occurrences attain it |
| [A missed optimum](cases/contrast.json) | $3\times3$ | Cost about 1.0007. Three of 280 partitions give cost one. See Figure 5 |
| [Two sites at large degree](cases/large.json) | $12\times10^{12}$ | Optimal with four rare roots in different factors. Log cost about 0.02083 |

Each supplied certificate follows the input name with **-proof.json**. The tests recompute and independently check all three and exercise altered records, exact scalar examples and real zeros inside the interval.

## Two factors with a relaxed degree cap

Use the same JSON format with **k** equal to two. The positional argument is the common degree cap, at least $\lceil n/2\rceil$ and strictly less than $n$. This version expands the occurrences. It is intended for moderate degree. Its checker verifies the scalar discrepancy directly and checks every norm on the full interval.

~~~sh
python3 -BSO software/slack.py cases/slack.json 6
python3 -BSO software/slack.py cases/slack.json 6 --check cases/slack-proof.json
python3 -BSO software/test_slack.py
~~~

The supplied degree-eight example splits into factors of degrees six and two. The monotonicity proof in Section 9.6 establishes optimality for this input. General inputs receive a verified allocation and an enclosure of its cost, with the small-budget bound of Section 8.4.

When the cap is close to the full degree and the roots are distant, enable **--window** to search a walk with small centered partial sums. The checker verifies the selected energy, size and slope deviation. If the window condition fails, the program uses the scalar method above. Both methods expand the occurrences, and the scalar search can take quadratic work.

~~~sh
python3 -BSO software/slack.py cases/window.json 32767 --window
python3 -BSO software/slack.py cases/window.json 32767 --check cases/window-proof.json
~~~

This degree-32,768 example splits off a single opposite pair. Both factors peak at zero. Section 8.6 gives an exact three-location family that exhibits the second scale of the bound.

## Reproduce an exact split

~~~sh
python3 -BSO software/witness.py 986 14 --bits 35
python3 -BSO software/witness.py 986 14 --bits 35 --check cases/height14.json
~~~

The example has one root at $-1$ and 985 roots at $a+14i$. The exact $a$ is the unique solution in $(0,1)$ of the calibration equation in Section 2. The certificate places it between $5530708947/2^{35}$ and $5530708948/2^{35}$. The factor containing $-1$ takes 492 copies of the high root. The other takes 493. The cost is exactly $5^{493/985}$, about $2.238$. Figure 1 compares the two factor moduli and the full product across the interval.

The positional arguments are the degree $n$ and integer height $R$. They must satisfy $R\ge13$ and $n-1\ge4(1+R^2)$. The optional positive bit count sets the width of the enclosure. The certificate stores its two integer numerators, with common denominator two to that power. The cost has a positive rational base and a rational exponent. Assignments and degrees remain compressed. For a second example, including odd degree, use

~~~sh
python3 -BSO software/witness.py 987 14 --bits 40
~~~

The checker recomputes the two endpoint comparisons by convergent positive series, validates the complete allocation and verifies the cost formula of Section 2. The formula concerns the implicitly defined exact root. Substituting a rounded root changes the input. Use trusted local input sizes. Large integer conversions may reach Python's decimal digit limit.

## An exact fourth-root example

A second family has a single zero at the origin, $p$ copies of $a+iR$ and $p$ copies of $-a+iR$. Here $a^2=R^2+(1+\eta)/2$ with the exact $\eta$ specified by the calibration in Section 2.2. For even $p\ge4(2R^2+1)^2$ and integer $R\ge13$, the allocation splits each distant type equally. The optimum is $[p/(2R^2+1)^2]^{1/4}$.

~~~sh
python3 -BSO software/shift.py --central 1838736 13
python3 -BSO software/shift.py --central 1838736 13 --check cases/center13.json
~~~

The supplied certificate gives cost exactly two at degree 3,677,473. Its **equal_degree** entry also appends a zero at $iR$ to the unmarked factor. Both factors then have degree 1,838,737 and the exact fourth power of the cost is $16(169/170)^2$. See Section 9.3 for the continuous proof. Both families use the same dyadic convention, with the numerator field naming the parameter being enclosed.

## A rational transfer at large degree

For any integer $h\ge4096$ divisible by four, the family in Section 6 has five distinct roots with rational real and imaginary parts. An equal division of all three repeated populations gives an unbounded normalization loss. A short exchange makes both factors peak at the same endpoint. With $h=4096$, just 4,096 exchanges reduce the cost from about 4.489 to exactly one, at degree 563,224,831,336,449 per factor.

~~~sh
python3 -BSO software/cubic.py 4096
python3 -BSO software/cubic.py 4096 --check cases/cubic4096.json
python3 -BSO software/verify_cubic.py 4096 cases/cubic4096.json
~~~

The case file lists each row in the order $-h,h/(1+2i),h,0,ih$. Both allocation matrices put the marked factor first. A pair of integer numerators and the indicated power of two enclose each of the initial maximum's location and the natural logarithm of the initial cost. The program uses the continuous comparison in Proposition 6.1, derivative bisection and a tangent estimate. It never expands the polynomial. The independent verifier isolates the real stationary points with Descartes’ rule and compares the continuous maxima by separate rational Taylor bounds. Its fixed precision can return an unresolved comparison on an especially close input. This is a family-specific calculation. At enormous degrees the example tests the mathematics of normalization and compressed computation, without suggesting that the quantum circuit itself is small.

## Run all checks

~~~sh
python3 -BSO software/check_witness.py
python3 -BSO software/zoom.py
python3 -BSO software/effective_check.py
python3 -BSO software/drawings.py
python3 -BSO software/shift.py
python3 -BSO software/cubic.py --test
python3 -BSO software/transfer_plot.py
python3 -BSO software/verify_cubic.py 4096 cases/cubic4096.json
python3 -BSO software/width.py
python3 -BSO software/test_balance.py
python3 -BSO software/test_slack.py
python3 -BSO software/resources.py
~~~

| Program | What it checks |
|---|---|
| [Certificate tests](software/check_witness.py) | Seven successful examples, six independent power brackets and twelve rejected alterations |
| [Compression checks](software/zoom.py) | Signed moments, replacement counts, reference parity, large linear terms and exact lower calibrations |
| [Potential checks](software/effective_check.py) | 102 rational weights with certified distant roots, 306 scale calculations, 1,316 clipping edges, energy signs and radial rounding |
| [Drawing checks](software/drawings.py) | 387 values in Figure 1 and 257 in Figure 2. The optional **--write** regenerates the drawing data |
| [Center and sign tests](software/shift.py) | Nine exact central calibrations, 5,006 clipping profiles, 1,024 sign vectors with parity corrections and five rejected alterations |
| [Transfer checks](software/cubic.py) | Eight transfer sizes through $2^{256}$, eight altered records and forty-eight exact moments in the cancellation examples |
| [Independent transfer verifier](software/verify_cubic.py) | All four continuous maxima and the supplied initial log bracket via polynomial root isolation |
| [Allocation tests](software/test_balance.py) | Three certificates with [independent checks](software/check_balance.py), two exhaustive benchmarks, 17,659 scalar examples, fourteen rejected alterations and three mixed inputs |
| [Slack checks](software/test_slack.py) | 6,902 scalar subsets, five damaged certificates, the joint-budget example and an invalid block choice |
| [Resource comparison](software/resources.py) | Recheck five norm certificates and the rounded sufficient-count multipliers in Section 9.7 |
| [Quota checks](software/width.py) | Prescribed split corrections and balanced degrees across the partition trees |
| [Transfer plot](software/transfer_plot.py) | 774 certified ordinates for the two windows in Figure 4. Use **--write** to regenerate the data |

The software implements the small-budget allocation, the two calibrated families and the five-site transfer. The other analytic bounds are existence results. There is no Lean formalization of the analytic estimates here. In the direct two-thread experiment, a split of cost $K$ causes rescaling by $K^2$ and a factor $K^4$ in a standard sufficient trial count. These are statements about normalization and an upper guarantee. A lower normalization bound alone gives no computational lower bound.

## Lean check of the scalar inequalities

[EffectiveScalar.lean](lean/EffectiveScalar.lean) checks the finite algebra in Lemma 8.2 with Lean 4.19.0 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). It assumes the ordering and opposite-increment properties imposed by the sorting rule. It proves the pair inequality, the squared bound at the actual group sign counts, the corresponding lower estimate for two values and the coefficient identity. The code does not formalize the sorting implementation, equality classification or analytic arguments.

From the checkout use the matching project under **../lean** once its mathlib environment has been built.

~~~sh
(cd ../lean && lake env python3 -BSO ../compression/software/check_lean.py)
~~~

For the extracted archive, run the following in a shell with Lean 4.19.0 on **PATH** and the matching mathlib environment on **LEAN_PATH**, from **anc/**.

~~~sh
python3 -BSO software/check_lean.py
~~~

The checker compiles the included source and queries all six public theorem dependencies. It rejects proof admissions, new axioms and dependencies beyond the standard Lean axioms for propositional extensionality, classical choice and quotient soundness.

## Build

Run pdfLaTeX on **compression.tex** three times with shell escape disabled. The figures use native TikZ and supplied data. The article builds without running Python. In the checkout, the following commands compare clean builds and then validate the committed source archive and PDF.

~~~sh
python3 -BSO build.py --write
python3 -BSO build.py --match
~~~

The **--write** option replaces the local archive and PDF only after an archive build and a separate TeX-only build agree. For a read-only archive check that allows a different TeX distribution, run the build script without options. The build script and the member list are checkout tools.
