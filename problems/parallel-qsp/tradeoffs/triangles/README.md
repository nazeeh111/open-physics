# Six norm evaluations certify optimal equal-degree factorization at three root locations

This directory contains the [paper](triangles.pdf), its [LaTeX archive](arxiv/triangles.tar.gz) and a standalone solver. Use Python 3.12 and its standard library. In the extracted archive, run the examples from `anc/`. At three physical root locations the solver requires full capacity. At one or two locations it also allows unused capacity. With three actual sites and one vacancy, four distinct rows can be necessary. The paper gives an example and a separate comparison bound. The proof concerns the product of the sup norms of the factors. All numerical bounds are on the full interval [−1,1].

## Start with a complete example

Save this one-line input as `window.json` in a fresh working directory with `software/` and `cases/` present.

```json
{"k":4,"q":16,"sites":[[0,60],[-1,2],[1,2]],"radius":1}
```

```sh
python3 -BSO software/triangle.py window.json proof.json
python3 -BSO software/triangle_check.py window.json proof.json --exact --bits 48
```

Both commands return a JSON report. The two rows of counts with positive multiplicity are `[16,0,0]` and `[14,1,1]`, each repeated twice. Thus two slots use the amplitude $x^{16}$, and two use $x^{14}(x^2-1)$. Their product before normalization is $P=x^{60}(x^2-1)^2$. The row norms are 1 and $(7/8)^7/8$. The full norm is $[(15/16)^{15}/16]^2$.
The optimum is approximately $K=4.27597$. Changing the radius to `"1/2"` forces one endpoint root per row and raises $K$ to about 28,394. This calculation gives a normalization cost. Any measurement budget also depends on the readout and accuracy.

## Reading and checking a proof

Each input specifies a number of slots `k` ≥ 2 and a slot capacity `q` ≥ 1. Supply exactly one list of locations.

- In `sites`, a pair is a real root and its multiplicity. A triple gives real part, imaginary part and multiplicity.
- In `quadratics`, the middle coordinate of a triple is the squared imaginary part. This permits roots with irrational heights while all squared distances have rational coefficients.
- Use integers or quoted rational numbers such as `"-1/4"` or `"1e-20"`. The positive integer counts are unsquared root counts for $P$. A double real root of the response counts once. Combine identical or conjugate sites before applying count constraints.
- Use at most three distinct squared distances when the counts sum to $kq$. Use at most two if there is spare capacity. The optional nonnegative `radius` limits the absolute deviation of every actual site count from its mean. It imposes no condition on spare capacity.

Each vertex records the first two counts. Recover the third by subtracting them from $q$. When a column is unused capacity, give it constant factor 1. The reader recomputes the actual row multiplicities and checks the whole inventory. This verifies the identity for the input
$R=|P|^2/\|P\|^2$ everywhere on the real line. To form the factors divide one monic slot by $\|P\|$, or distribute that scale. Normalizing every slot by its own norm instead produces response $R/K^2$.

The two integers in each log enclosure are numerators. Divide by $2^p$ with `p = report["log_K"]["denominator_power"]`. A default 48-bit request guarantees absolute log error at most $2^{-48}$. Exactness has its own flag.

| Reader status | What it proves |
|---|---|
| `unit` | Cost is exactly one. |
| `edge` | A forced face gives an optimal table by adjacent rounding. |
| `exact` | All required triangle inequalities hold. The chosen table is optimal. |
| `interval` | The optimum and chosen log cost are enclosed to the requested accuracy. A cheaper table may exist. |

Use `--exact` on the reader to reject an unresolved decision. Increasing `--bits` between 8 and 4096, with a fresh search file, can resolve near ties. The implementation does not use the theoretical separation bound and cannot promise an exact answer at the maximum setting. The cases `close-48` and `close-96` demonstrate this explicitly. The first selects the more expensive plan with a valid enclosure, the second certifies the unit optimum.

## Pause and resume

```sh
python3 -BSO software/triangle.py window.json journal.json --steps 0
python3 -BSO software/triangle.py window.json journal.json --resume --steps 1
python3 -BSO software/triangle.py window.json journal.json --resume
python3 -BSO software/triangle_check.py window.json journal.json --exact
```

A checkpoint gives no cost guarantee. A completed proof has a different format. The producer validates the starting point on resumption and recomputes needed row costs. The same precision and decoded problem must be used. An existing finished proof is checked again on resume. Use one writer per file and a normal local filesystem with hard links and atomic replacement. No protection against competing writers is promised.

## Reproduction

```sh
python3 -BSO software/example.py
python3 -BSO software/bench.py
python3 -BSO software/bench.py --make my-proofs
python3 -BSO software/bench.py --make my-proofs --resume
python3 -BSO software/bench.py --check my-proofs
python3 -BSO software/triangle_tests.py
python3 -BSO software/stress.py
python3 -BSO lean/check.py --finite --solver software
```

The stress checks include two one-vacancy counterexamples, the exact radius formula at both parities, short dyadic witnesses for the comparison lower bound and 1,962 searches on convex costs. Deliberately inconclusive comparisons test the linear error estimate. The example rechecks the figure against all 149 unordered tables. The benchmark has 20 cases including a near tie, spare capacity, the two window allocations, twelve large repeated-root cases and three nonreal cases. Without options it reads the certificates in [cases/walk](cases/walk) without importing the producer. With `--make`, it reports search statistics for new work. Comparisons count attempted sign tests, including inconclusive and repeated ones. The producer and reader row counts refer to distinct cached row values in each phase of work, excluding the separately computed full norm. Run in a new directory to reproduce the full search counts.

For a formal replay use Lean 4.19.0 with mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). Copy the three files in `lean/` to a directory called `lean/` under a Lake project with mathlib available. From the project root run

```sh
lake env sh -ec '
  export LEAN_PATH="$PWD/lean:$LEAN_PATH"
  lean -j 1 --root=lean -o lean/Triangle.olean lean/Triangle.lean > lean/Triangle.log 2>&1
  lean -j 1 --root=lean lean/TriangleWalk.lean > lean/TriangleWalk.log 2>&1
  python3 -BSO lean/check.py
'
```

The audit matches 223 and 28 theorem declarations to their kernel dependency reports. It allows only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. A separate finite check covers 3,790 combinations of triangles and convex objectives, including 1,226 exact supporting cases.

To build the paper from an extracted archive, run `pdflatex -no-shell-escape triangles.tex` three times at its root. In the repository `python3 -BSO build.py --match` checks the archived files and the byte-for-byte rebuild under the original toolchain. Other TeX versions can change PDF bytes. The member list names every file in the source archive.



## Exhaustive three-site reference study

The study checks each solver choice against every feasible small count table. It also checks that the dyadic intervals for the chosen cost, the minimum, the full norm and each reported slot norm contain independently computed intervals.

### Reproduce

With Python 3.12 and the files alongside `triangle.py` and `triangle_check.py`, run

```sh
python3 -BSO software/tri_oracle_tests.py
python3 -BSO software/tri_cases.py 512
```

The study needs only the standard library and the solver being tested.

The optional `--verbose` flag lists each run. With no arguments the study uses 512 inputs. The default summary is saved in [tri_cases.json](cases/tri_cases.json).

### Results

| Quantity | Count |
|---|---:|
| Generated inputs | 512 |
| Three sites / two sites | 487 / 25 |
| Squared-height inputs | 128 |
| Explicit radius inputs | 341 |
| Largest degree | 25 |
| Unordered tables | 5,353 |
| Tables with labeled slots | 223,927 |
| Solver reports, including eight repeats with a saved starting triangle | 520 |
| Proof kinds `unit` / `exact` / `edge` | 305 / 208 / 7 |
| Row log enclosures checked | 1,254 |
| Exact ties resolved by factor cancellation | 15 in 10 reports |

Each of the 520 choices was proved optimal by the reference calculation. All 1,254 row intervals and all 520 intervals of each of the three other kinds passed containment. Table counts include each generated input once. Solver and enclosure counts include the eight repeated calls. In the eight repeated runs the solver stops before any strip searches and resumes from the returned record. A problem confined to a point or line needs no search.

The input generator uses seed 62517 and the original draw order. The requested accuracy alternates between 8 and 48 bits. For each generated input, serialize the two-element array `[problem,bits]` using sorted JSON keys, compact separators and a trailing newline. The SHA-256 digest over the concatenated records is `d9a719f44312223630268935e1e249ca148f0e0524457a23201c2feb12fe9f0c`. The regression test fixes this digest.

### Scope and independent calculations

`tri_oracle.py` has no solver or verifier imports. It handles small trusted inputs with one to three distinct squared-distance functions on \([-1,1]\), positive integer multiplicities, \(k\ge2\), \(q\ge1\) and total degree \(kq\). In `sites`, a triple \([a,b,m]\) gives the rational real and imaginary parts and the multiplicity. In `quadratics`, the second coordinate is a nonnegative rational squared height. A pair \([a,m]\) denotes a real site in either format. The optional nonnegative rational radius applies to every individual count. Coordinates may be integers or quoted fractions and decimals. The full table list and polynomial expansion make the method expensive at large sizes.

Only `tri_cases.trials` imports the solver and its checker. The study asks for a checked exact report and then independently expands the compressed choice. For each vertex \((x,y)\) recover the row \((x,y,q-x-y)\). Enumerate multisets of \(k\) such rows, requiring a unique multiset with the supplied inventory. Padding at missing sites must be zero. The reported rows must agree with the decoded choice, including repetition counts.

### Count tables

A row \(u\) has nonnegative integer coordinates of sum \(q\). For each site with total \(m_i\), the generator checks \(u_i\le m_i\) and
\[
          |k u_i-m_i|\le kR,
\]
using the input radius \(R\), or \(q\) by default. Recursion chooses rows in nondecreasing lexicographic order, subtracts their counts and fixes the last row to the remaining inventory. This yields every feasible unordered table once. A table with row frequencies \(c_u\) contributes \(k!/\prod_u c_u!\) labeled tables. Copies within a site are indistinguishable.

The test suite checks this labeled count for every input by a second algorithm. It generates legal rows as multisets of site indices, then convolves integer multiplicities of partial inventories across the labeled slots. This calculation avoids both the sorted recursion and the factorial weights.

### Continuous maxima

For a vector of counts \(u\), substitute \(x=2t-1\) and expand the entire squared modulus
\[
   P_u(t)=\prod_i\left(4t^2-4(1+a_i)t+(1+a_i)^2+h_i\right)^{u_i},
       \qquad 0\le t\le1.
\]
Here \(h_i\) is the squared height. The power coefficients are integers divided by a common positive denominator. At degree \(d\), if the rational coefficients are \(p_j\), the Bernstein controls are
\[
       c_i=\sum_{j=0}^{i}p_j\binom{i}{j}/\binom{d}{j}.
\]
The Bernstein basis is nonnegative and sums to one. Every control maximum bounds the corresponding interval from above, and endpoint evaluations are lower samples. De Casteljau subdivision at the midpoint is exact. At subdivision level \(j\), the algorithm uses sums instead of averages and shifts the extracted endpoints by \(d-j\) powers of two, multiplying the denominator by \(2^d\) for each child.

A priority queue refines the largest upper bound. An interval is discarded only if its upper bound is at most the best sample. The search stops when the relative gap is at most \(2^{-B}\), where \(B\) is the requested bit count plus 80 in this study. On a cell \([a,a+h]\), the local power coefficients of positive degree are \(h^j P_u^{(j)}(a)/j!\). Hence the controls approach \(P_u(a)\) uniformly as the width tends to zero. This gives termination for the nonzero products here. The proof needs no stationary point isolation.

When exactly two real sites \(a,b\) with positive counts \(v,w\) are active, the only possible interior nonzero extremum occurs at \((vb+wa)/(v+w)\), by differentiating the product. Direct evaluation there and at the endpoints gives the exact rational squared maximum. The implementation also checks this value against the Bernstein enclosure.

### Optimality and equality

For each unordered table multiply the row bounds to enclose the product of squared slot norms. The minimum of the lower endpoints and the minimum of the upper endpoints bound the true minimum product. Divide by the full squared norm using reversed denominator endpoints, and use \(K^2\ge1\). The reference minimum is computed before the solver runs.

Compare the chosen product with each competitor before division. Disjoint intervals settle strict order. Equal unknown factors may be canceled when their multisets of sites with counts agree up to reflection of the real axis coordinate \(x\mapsto-x\), separately in each row. Exactly known rational factors are then compared by multiplication. A common maximizing endpoint or identical rows proves \(K=1\) directly. With any unresolved comparison the oracle returns `exact=False`, and the study fails. A proved cheaper table is returned in `better`. Precision can be increased for near ties. These equality rules suffice for the fixed study and can leave other algebraic equalities unresolved.

From the software directory, this example exposes a suboptimal table on two real sites.

```python
from tri_oracle import Oracle

case = Oracle({"k": 2, "q": 2, "sites": [[-1, 2], [1, 2]]})
result = case.audit([(2, 0), (0, 2)])
print(result["chosen"], result["minimum"], result["better"])
```

The chosen squared ratio is 256. The two equal rows \((1,1)\) give squared ratio one.

### Independent natural logarithms

For any positive rational endpoint reduce \(x=2^e w\) with \(1\le w<2\). Use
\[
    \log w=\sum_{j\ge1} z^j/j,\qquad z=1-1/w\in[0,1/2].
\]
The same formula at \(w=2\) supplies \(\log 2\). Let \(S=2^B\), \(v_1=\lfloor Sz\rfloor\) and \(v_{j+1}=\lfloor v_jv_1/S\rfloor\). The scaled power errors \(E_j=Sz^j-v_j\) obey \(0\le E_{j+1}< E_j/2+2\), so \(E_j<4\). Summing \(\lfloor v_j/j\rfloor\) through \(B\) terms loses fewer than \(5B\) units. The scaled tail is at most \(1/(B+1)\). Add \(5B+1\) units to the lower bound to obtain an upper bound. For negative \(e\), reverse the endpoints when multiplying by \(e\).

The polynomial and ratio enclosures are squared. Divide the integer log bounds by \(2S\) to obtain bounds for the unsquared quantities. If the report has dyadic numerators \(a,b\) and denominator power \(p\), require
\[
        a/2^p\le L_{\rm ref}\le U_{\rm ref}\le b/2^p .
\]
Both ratio intervals must also have nonnegative lower endpoints and width at most the requested absolute log tolerance. All comparisons use integers or fractions. Failure of containment can indicate a need for more reference precision and is never counted as a pass.

## Formal statements

Take $k>0$ slots, each of degree $q$. Keep the first two counts of a row $v=(x,y)$ and recover the third as $q-x-y$. Each count belongs to a prescribed integer interval. This includes a radius around its mean after rounding inwards. Let $m=(m_1,m_2)$ be the inventory of the two stored counts. The third total is $kq-m_1-m_2$. A plan consists of distinct or repeated row records and positive integer repetitions. The total number of slots and the two stored totals must agree with the input.

For three complex sites $z_1,z_2,z_3$ define
$$
 P_v(t)=(t-z_1)^x(t-z_2)^y(t-z_3)^{q-x-y},\qquad
 f(v)=L\log\max_{-1\le t\le1}|P_v(t)|.
$$
The positive scale $L$ is measured in units per natural logarithm. In the numerical checks $L=2^b$. When an exponent is zero the factor is one even at the corresponding site. Let $H$ denote the maximum of the full product. For records $v_i$ repeated $r_i$ times the objective satisfies
$$
 \sum_i r_i f(v_i)-L\log H=L\log K,\qquad
 K=\frac{\prod_i\|P_{v_i}\|_\infty^{r_i}}{H}.
$$
The product identity holds at every real input. The Lean proof derives attainment, positivity and the ratio identity. It treats the product of unsquared norms. The pointwise probability and measurement consequences of a particular quantum circuit require separate arguments.

### The local certificate

Let $A,B,C$ be feasible lattice vertices with $|\det(B-A,C-A)|=1$. Suppose a feasible plan uses only these three rows. One or more vertices may have zero weight and can then be omitted from the plan. Let $p$ be the unique affine function matching the three row costs. At each edge consider the opposite corner, for instance $D=A+B-C$ for the edge $AB$.

| Edge | Opposite corner | Test when the corner is admissible |
| --- | --- | --- |
| $AB$ | $A+B-C$ | $f(A)+f(B)\le f(C)+f(A+B-C)$ |
| $BC$ | $B+C-A$ | $f(B)+f(C)\le f(A)+f(B+C-A)$ |
| $CA$ | $C+A-B$ | $f(C)+f(A)\le f(B)+f(C+A-B)$ |

These three tests are equivalent to $p\le f$ at every admissible integer row. This is `six_rows_iff`. All plans with the same inventory have the same summed affine price, proving optimality of any feasible choice supported on $A,B,C$. If all three rows occur, the tests are necessary by exchanging opposite corners. For zero repetitions necessity for the selected plan is more delicate. The certificate still establishes sufficiency.

**Why three neighbors control the whole polygon.** An admissible lattice point $v$ has integer affine coordinates summing to one. Set $H=f-p$ for this paragraph. If the coordinates are $(1+s+t,-s,-t)$ with $s,t\ge0$, then $A$ is a weighted average of $v,B,C$. As $H(A)=H(B)=H(C)=0$, Jensen's inequality gives $H(v)\ge0$. In the remaining case relabel to $(s,t,-w)$ with $s,t\ge1$ and $w=s+t-1$. Then
$$
 wD=v+(t-1)A+(s-1)B,\qquad H(v)\ge w H(D).
$$
The equality proves $D$ is admissible. A local loss of at most $E$ implies $H(v)\ge-q^2E$ since $w$ is an absolute determinant in the square $[0,q]^2$. The total loss is at most $kq^2E$. This proof works with only the integral Jensen inequalities. A continuous convex extension is sufficient.

**Why the determinant matters.** For vertices $(0,0),(2,0),(0,2)$ in their triangular hull all three opposite corners are outside. For $f(x,y)=x^2+y^2$ the interpolant is $2x+2y$. At $(1,0)$ it exceeds the cost by one. The unimodularity hypothesis rules out this example.

### Why there is an optimum with at most three records

The main existence argument is independent of the price search. The proof uses a common positive integer denominator $d$. The row weights $W_i/d$ sum to $k$, and their weighted vector sum equals $m$. Repeated points cause no difficulty.

1. With four or more rows, take a nonzero integer affine dependence on four of them. Orient it so that subtracting the dependence can only decrease the bill. Continue until some repetition vanishes. This step preserves the total, inventory and rationality. Then discard a zero row record.
2. With at most three rows, reduce $W_i$ modulo $d$. Nonzero remainders sum to $d$ or $2d$. In the latter case all three remainders are positive, so replacing each by its complement to $d$ gives a new sum $d$. In either case the resulting $r_i$ satisfy $0\le r_i<d$ and $\sum_i r_i A_i=dv$ for an integer point $v$. The mean lies in the domain. The congruences give $d\mid r_iW_j-W_i r_j$.
3. Choose $i$ minimizing $W_i/r_i$ among $r_i>0$. Replace $A_i$ by $v$, set the new numerator there to $W_i$, and use $(r_iW_j-W_i r_j)/d$ elsewhere. The new denominator is $r_i<d$. All numerators are nonnegative integers. The change in cost has the favorable sign by Jensen at $v$.
4. The number of records decreases in the first stage. In the second the sum of the denominator and the number of records decreases. This proves `integer_hull` for every rational mixture without an assumed supporting plane. Finite minimization gives `exists_optimal` and then `window_optimum`.

This constructive argument proves existence and exact comparison with rational decompositions. It supplies no polynomial time bound for the denominator descent. The formal theorem does not quantify over arbitrary irrational weights. For a finite rational point set and integral inventory the corresponding equality with the real lower convex envelope also follows externally by rational linear programming on the feasible weight polytope.

### Units and exact ties

The theorem `unit` establishes $K=1$ from a shared maximizing point. It allows zero exponents and repeated factors. `endpoint_max` proves the easy endpoint rule based on the real parts of the active sites. A sharper signed test works even when a maximizing point equals an inactive site. Write $d v=\sum_i w_i A_i$ with $\sum_i w_i=d>0$ and signed integer weights. If the positive-weight rows all maximize at the same $t$, the count relation prevents a site equal to $t$ from occurring in $v$ or any negative-weight row. Evaluate the linear log expression at $t$ to obtain
$$
 d f(v)\ \ge\ \sum_i w_i f(A_i).
$$
This proves `signed_lower`. A single positive-weight row always has a maximizing point. Taking weights $(1,1,-1)$ gives `shared_edge`, a sufficient proof of one exact edge sign.

### Two interval mechanisms

The six-row comparison admits two independent ways to use certified dyadic row intervals $[\ell_v,U_v]$ of width at most two units.

* For true-price comparisons use the largest nonnegative edge error $E$ computed from $U_A+U_B-\ell_C-\ell_D$. The raw total gap is at most $kq^2E$ units. After division by $2^b$ this bounds the additive error in $\log K$.
* The `count-triangle-2` verifier may instead compare the integer-valued cost $g(v)=U_v+4\|v\|^2$. The equality of the linear part at a barycenter and the unit squared distance to any different integer row absorb all rounding errors. `raised_convex` therefore proves Jensen for $g$. Three successful tests give an exact optimum for $g$ and a true row-sum gap at most $k(4q^2+2)$ units. Adding two units covers the full norm. With $k<2^\beta$, $q<2^\gamma$ and requested fractional bits $r$, the choice $b=r+\beta+2\gamma+4$ suffices by `raised_bits`. The checker may also establish exact optimality by the true-price tests. The supplementary theorem `triangle_accuracy` covers either choice and concludes that the selected log ratio exceeds any competing log ratio by at most $2^{-r}$.

## Declaration guide

| Result | Main Lean declarations |
| --- | --- |
| Window feasibility and exact objective | `window_necessary`, `cyclic_plan`, `window_optimum` |
| Norm positivity, products and normalization | `attained`, `peak_pos`, `product_identity`, `full_log`, `one_le` |
| Jensen for actual polynomials | `safe_identity`, `true_convex` |
| Rational mixtures and exact integral compression | `orient_relation`, `compress_mix`, `find_residues`, `denominator_step`, `integer_hull`, `exists_optimal` |
| Recovering repeated rows | `cramer`, `triangle_plan` |
| Signed lower bound and unit witnesses | `signed_lower`, `single_active`, `shared_edge`, `unit`, `endpoint_max` |
| Six-row equivalence and necessity | `six_rows_iff`, `six_rows_optimal`, `necessary_checks` |
| Actual multiplicative cost | `six_exact_ratio`, `six_log_gap`, `six_log_bits` |
| Four-unit quadratic and width | `raised_convex`, `raised_optimal`, `raised_width`, `raised_bits`, `raised_log_floor` |
| Auxiliary support proof | `real_witness`, `support_strict`, `weak_price`, `strong_off`, `exact_certificate` |
| Auxiliary contact geometry | `contact_bound`, `integral_repetitions`, `contacts_unimodular` |
| Supplementary boundary proof | `forced_line`, `adjacent_optimal`, `exposed_by_site` |
| Supplementary precision guarantee | `raised_gap`, `triangle_accuracy` |
| Supplementary strip identities | `unique_improvement`, `slope_order`, `double_length`, `perturb_nonzero`, `piece_step` |

## Verification boundaries

The proof files include an alternative approach based on affine lower bounds. Its hypotheses and extra contact tests are separate from the six-row procedure. The main geometric and integer optimization theorems work for arbitrary row costs obeying the integral Jensen inequalities and arbitrary domains closed under admissible integral averages. The polynomial result specializes this to the saturated three-site model, including sites of zero inventory. The analytic specialization uses three actual complex factors. The implementation's separate two-site slack convention inserts constant factors as placeholders. That additional identification is outside the analytic specialization.

The Lean code does not parse a JSON document, formalize the Python interpreter, implement the norm oracle, or check an individual certificate file. Its hypotheses include correct row intervals and, for the earlier method, pointwise logarithm enclosures. In particular numerical endpoint witnesses, integer power cancellation and the Python reconstruction of candidate maximizers are separate implementation checks. The supplementary strip facts prove ingredients of the search. They do not by themselves establish complete execution, exact query complexity or termination of the Python program. An output six-row certificate is independent of how the triangle was found.

The formal scope includes neither a quantum query lower bound nor a claim about measurement complexity. No originality claim is made for the geometric statements.
