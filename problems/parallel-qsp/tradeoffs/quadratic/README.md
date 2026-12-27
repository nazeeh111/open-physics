# Two quadratic amplitudes in parallel quantum signal processing

Two small circuits can run at once. Each has to fit its own probability scale. What if their peaks occur at opposite ends of the input interval? The best way to split the work can still lose almost the entire signal.

The paper determines the exact worst loss for two slots of degree at most two. On $[-1,1]$, take a globally nonnegative polynomial of the indicated degree and norm one. Minimize the product $K$ of the two amplitude norms, then maximize over inputs.

| Target degree | Worst optimal $K$ | Best joint success probability at a target peak |
| ---: | ---: | ---: |
| 6 | 3.355301397608… | about 8.88% |
| 8 | 6.639239662064… | about 2.27% |

The last column is $1/K^2$ for the worst input under direct scalar normalization. The **multiplier** returned by the software is $A=K^2$. A trace estimator with absolute shot range bounded by $A$ has the sufficient budget $\lceil 2A^2\log(2/\delta)/e^2\rceil$ for statistical error $e$ and failure probability $\delta$. Approximation and implementation errors are separate. The range guarantee can overestimate the number of useful shots. A large $A$ alone gives no computational lower bound.

### Why the worst example changes

The exact worst inputs are squares of $(x+a)^m(x-b)$ after normalization and possibly reflection. Here $m=2$ or $3$. One root is repeated, so the choice of partners is limited. If we can change the input within a uniform error $\eta$, lifting a multiple zero by a small constant can split it into well separated roots. The designer can take advantage of this separation. The hardest inputs at that tolerance already split the cluster in a more resistant pattern.

| Log reduction from the maximum exact cost | Degree 6 | Degree 8 |
| --- | --- | --- |
| Improve the fixed exact extremizer | $\sim1.05984\,\eta^{1/4}$ | $\sim1.35128\,\eta^{1/6}$ |
| Worst input after each is improved | $\sim0.96965\,\eta^{1/2}$ | $\sim0.97797\,\eta^{1/3}$ |

The second row allows the original target to depend on $\eta$. Approximants may have any degree up to eight, must be globally nonnegative, and need not have norm one. For pointwise relative error, the worst cost instead equals $\sqrt{1-\eta}$ times the corresponding exact constant.

The earlier [direct factorization study](https://github.com/nazeeh111/open-physics/tree/255b6a2be2c5270238b972653396d82a7b981eaf/problems/parallel-qsp) gives the candidate constants within a two-type family. Here the exact optimization includes every complex root list at these degrees. The perturbation result is asymptotic. Neither result determines the sharp general power of the local degree.

## Try the factorizer

Use CPython 3.12 and the standard library. From this directory, or from `anc` in the source archive, run

~~~sh
out=$(mktemp -d)
python3 -BSO software/solve.py cases/input-8.json "$out/plan.json"
python3 -BSO software/check.py cases/input-8.json "$out/plan.json"
~~~

The first command tries the original response, a small constant lift and two perturbations from the proof. Add `--both` to also try their reflections. It creates a new file and refuses to overwrite an existing one. Failure to isolate a proposed root or reach a requested precision does not prove impossibility. If a rational coefficient exceeds the interpreter’s digit limit, the solver can try a rounded dyadic proposal. It verifies all bounds again before accepting it. The second command verifies the plan against the supplied input independently of the proposal search.

For your own target, use three or four pairs $[u,v]$ with $v\ge0$. Each contributes $(x-u)^2+v^2$ to a monic product $T$. The target is $T/\|T\|_\infty$. This convention represents both a pair of conjugate zeros and a double real zero. Repeat pairs to encode multiplicity. Write rationals as integers or quoted fractions or decimal strings. The tolerance is an absolute error on the whole interval, from zero inclusive to one exclusive.

~~~json
{"objects":[[-1,0],["-1/2",0],[1,0],["1/2",0]],"tolerance":0}
~~~

For this input the multiplier is exactly 9. The zero-based pairing is `[[0,2],[1,3]]`. The two amplitude polynomials can be taken as $x^2-1$ and $4(x^2-1/4)$, with norms 1 and 3.

### Read the certificate

* `multiplier` encloses the best squared cost for **this response**. The selected pairing attains the upper bound or better. The internal relative gap is at most $2^{-60}$ before decimal display. A true `strict` means the chosen labeled pairing beats both other labeled choices. False can indicate a tie or overlapping intervals.
* `bias_upper` bounds the maximum absolute error including the normalization of $T$. The fixed input is independent of the certificate. Preserve it with the plan.
* For an exact plan, use the input list in the printed order. For a changed plan the file contains ascending monomial coefficients of the new response and rational disks $[u,v,r]$. Each disk specifies its unique exact upper-half-plane root. `pairing` indexes **these disks** for a changed response.
* To recover the factors, multiply $(x-z)$ for each list of indices. Multiply one product by the positive square root of the response's leading coefficient. The exact case uses $1/\|T\|_\infty$ as that coefficient. For a changed response use the final entry in `response`. A center rounded to a float is only an approximation to its root.
* The checker uses Taylor bounds on disjoint disks, exact rational Bernstein subdivision, and all three allocations. It accepts changed responses of degree six or eight with simple nonreal roots. It can reject other feasible approximants. The search returns the smallest certified upper bound it finds. Its guarantee about the best pairing does not extend to the best change at finite error.

## Reproduce the evidence

~~~sh
python3 -BSO software/finite.py
python3 -BSO software/support.py
python3 -BSO software/regression.py
python3 -BSO software/study.py
python3 -BSO software/study.py --make "$out/recomputed"
~~~

The finite checks cover the strict rational estimates in Section 2. The support checks verify interval contractions, contact signs, interpolation weights and the two leading minimax constants. Decimal iteration is used for proposals. Integer enclosures are used for proofs. The regression tests include three analytic controls and 17 damaged inputs or certificates. Further tests check output recovery and enclosures of very small numbers.

The [study](cases/study.csv) has 16 inputs. Each JSON record contains the target and all plans, plus any proposal refuted by a negative rational evaluation. The columns `outer` and `middle` are the directions $P_0$ and $P_*$ in the paper. The reported quantity is $\log(C/K(S))$ divided by $h$ for fixed inputs and $h^2$ for moving ones, with $h=\eta^{1/(2m)}$. Higher values mean lower cost. The rounded values are verified by a rational series for the inverse hyperbolic tangent. The verifier checks the displayed rows when the LaTeX source is present.

The last command regenerates the evidence from scratch. Rerunning it in the same directory verifies and keeps completed cases. The inputs are individually normalized after rounding root coordinates to 36 places. The proofs apply to the exact rational inputs. The numerical experiment illustrates the limits. The analytic arguments establish them.

## Lean and the source bundle

The [Lean file](lean/Dual.lean) proves eight algebraic steps in the minimax calculation. These include the lower bound for centering, the linear and quadratic interpolation gaps, an arithmetic–geometric mean inequality, both lower bounds on the scaled loss after reduction, and the two residual identities. It assumes the analytic hypotheses in the stated lemmas. The unrestricted extrema, analytic reduction, root estimates and interval certificates are outside that file. Use Lean 4.19.0 and the pinned mathlib dependencies.

~~~sh
cd lean
lake exe cache get
lake env lean -DwarningAsError=true Dual.lean
~~~

The eight axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

In the repository, `python3 -BSO build.py --write` creates `two.pdf` and `arxiv/two.tar.gz` from the explicit `members.txt` list. The build checks that compilation from the archive agrees with a separate TeX-only build. Use `--match` to require byte identity with the saved PDF on the same TeX distribution. In an extracted source archive, run pdfLaTeX three times on `two.tex` from its directory. The evidence is under `anc`.

This is an unrefereed research manuscript. No hardware measurements were used.
