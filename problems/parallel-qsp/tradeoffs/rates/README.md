# Three root locations and exponential rates in parallel quantum signal processing

The same polynomial can give drastically different signals on parallel circuits. Try the example below before reading the proofs. All results here concern exact products, with all slots at capacity.

## Why changing the order matters

Take the amplitude $P(x)=x^{44}(1-x^2)^2$. It has forty-four zeros at 0, two at −1 and two at 1. Put twelve roots into each of four slots.

| Where to put the two roots at 1 after giving −1 to slots 1 and 2 | Squared cost |
| --- | ---: |
| Continue into slots 3 and 4 | 244,152,754.69 |
| Restart at slots 1 and 2 | 19.20 |

Each factor must be scaled by its own maximum magnitude on $[-1,1]$. The first allocation puts the maxima of two pairs of factors at opposite ends. Restarting puts both exceptional roots into the same two slots. The table rounds the values in the [certificate](cases/opposite.proof.json). Its **squared cost** is the product of squared slot norms divided by the squared norm of $P$. In the direct scalar experiment, a peak of the normalized response has joint success probability equal to the reciprocal of this cost.

If both exceptional sites are near the same endpoint, continuing can be better. The [one-end example](cases/one-end.json) has squared cost one under continuation and more than 173,354 under restart. The theorem specifies one rule that always has the right worst-case power. The code can also check both and keep the better upper bound.

## What the proofs establish

- With at most **three distinct locations**, the sharp power of the slot degree $q$ at each fixed number $k$ of slots is $h_k=\lfloor k^2/4\rfloor/k$. The bound is uniform even when the sites are complex or approach one another as the degree grows. A root and its conjugate have the same magnitude on the real interval.
- With four real locations a construction improves the leading lower constant of the best two-location family. It extends the earlier two-slot construction to any fixed width. A second family, made with Laguerre polynomials, gives $W(k,q)\ge c_0\,64^{k/4} q^{h_k}\exp(-Ck\log(q)/q)$ for $q\ge6$. The positive absolute constants are existential. The powers $k/4$ and $h_k$ belong to different factors for odd $k$.
- At $q=2$ the worst amplitude cost per slot in the limit of large width is between 3.53 and 4.40. The exact limit is unknown. An explicit family already exceeds the worst linear-factor cost for $k\ge90$.
- The five-site result concerns a fixed background with equal limiting peaks and tuned heights. With $s\ge2$ such sites, the rank defect is at most $\lfloor(s-2)/3\rfloor$ and is zero through five sites. This does not settle the exponent for arbitrary five-site inputs.

The unrestricted power remains open, including at $k=2$. A normalization multiplier alone cannot lower-bound the work of a general quantum algorithm.

## Build and reproduce

The TeX file at the root is `rates.tex`. Run `pdflatex -no-shell-escape -halt-on-error rates.tex` three times. All figure data and references are supplied in the TeX sources. The optional computational checks use Python 3.12 with the standard library. In an extracted source bundle, change into `anc/` for all the commands below. In the project checkout use this directory directly.

```sh
python3 -BSO software/lower.py
python3 -BSO software/gamma.py
python3 -BSO software/cap.py
python3 -BSO software/rank.py
python3 -BSO software/site_study.py
python3 -BSO software/figures.py
```

The first four files check the numerical inequalities in the arguments using integers and rational bounds. `cap.py` verifies the upper bound on the whole disk by testing signs of polynomial coefficients over 5,182 rectangles with 26,542 associated intervals. It uses integer arithmetic and can take longer than the other checks. The study verifies the assignments, continuous extrema and all small count searches. The last file checks the plotted coordinates. Figure samples illustrate the mathematics. The inequality proofs do not use samples as upper bounds.

### Factor a new list

```sh
out=$(mktemp -d)
python3 -BSO software/three.py cases/opposite.json "$out/proof.json" --search
python3 -BSO software/three_check.py cases/opposite.json "$out/proof.json" --require-search
python3 -BSO software/three.py cases/long.json "$out/fast.json"
python3 -BSO software/three_check.py cases/long.json "$out/fast.json"
```

Start with this JSON. Each site is an array of real part, imaginary part and multiplicity. Use integers or quoted fractions such as `"1/8"`. Each multiplicity counts amplitude roots, so the response has twice their total degree.

```json
{"k":4,"q":12,"sites":[[0,0,44],[-1,0,2],[1,0,2]]}
```

An output row gives the number of copies of each site assigned to a slot. The conventions merge conjugates by reflecting below-axis locations, sort by decreasing multiplicity and then by real and imaginary parts, and pad to three columns. For a row $u$ the monic factor is $\prod_i(x-z_i)^{u_i}$. The column totals certify the identity with the given representatives. Reflecting a root preserves the squared magnitude. The common leading scale can be applied separately.

The quantities called `squared` in the proof are pairs of integers divided by $2^{\text{bits}}$. The checker prints outward decimals. `choice` is a candidate with the least verified upper endpoint and `prescription` is the geometric rule of the theorem. `stride` distributes the sorted list cyclically and `block` uses consecutive groups. Infeasible restart is omitted. The independent reader recomputes the named rules, counts and bounds without calling the optimizer. It uses the same small rational arithmetic module as the proposal code.

Use `--search` only for small inputs. It enumerates count tables, ignoring permutations of equal slots. This implementation limits the search to $k\le12$ and $kq\le100$ and can be slow near those limits. The minimum is enclosed even when different assignments cannot be separated. The two larger cases in [the results](cases/three.csv) are comparisons only. The method handles high multiplicities without expanding the full polynomial. Integer sizes, run time and memory still grow with the degree and output precision. For a general input in coefficient form see the [full factorizer](https://github.com/nazeeh111/open-physics/tree/2139fb62197f954da4bed9826720cccbdc8298a4/problems/parallel-qsp/tradeoffs/software).

### Regenerate, resume and check

```sh
out=$(mktemp -d)
python3 -BSOu software/site_study.py --make --root "$out/cases"
python3 -BSOu software/site_study.py --make --root "$out/cases"
diff -qr cases "$out/cases"
```

Each completed file is checked on the next run. The solver refuses to replace an existing output. Use a fresh destination after an incomplete write or an input change. The four negative controls alter a degree, a bound, a table count and the declared choice.

### Formal coverage

With Lean 4.19.0 and mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) on the Lean import path, run `lean -j 1 lean/Charges.lean` and `lean -j 1 lean/Angular.lean`. Alternatively pass the absolute path to each file to `lake env lean` from a configured mathlib checkout. Five statements cover the sharp integer cut, positive mass of a zero-sum vector and the two endpoint charges. Five further statements cover angular pair weights, the finite price inequalities, the squared modulus identity and the quadratic vertex bound. Each file prints its axiom dependencies. The analytic arguments, assignment duality, the numerical cover and data verification are separate.
