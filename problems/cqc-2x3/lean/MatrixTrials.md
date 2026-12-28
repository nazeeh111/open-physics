# Replaying a matrix test on an archived rectangle

[Uniform implication](MatrixChecks.md) · [Input generator](certificates/matrix_replay.py) · [Guard proofs](certificates/CQC/MatrixGuards.lean) · [Dependency report](certificates/matrix-guard-axioms.txt)

Each application needs a recorded rectangle, a binary subdivision, series lengths and a sequence of pivots for each of the nine Bernstein controls of each matrix. A proposal determines a Boolean expression. A proof of its evaluation to true, together with the recorded corner restrictions, gives both inequalities at every admissible point of that rectangle.

The [complete matrix archive](MatrixArchive.md) records the subdivision, series lengths and pivot schedules for all 1,753 entries. It includes the separate integer calculation on 5,608 leaves and the Lean readback of all 681,444 pivot coordinates.

## Domain checks

Lean evaluates the scale and radius conditions on the unsplit entries `rB01_0001`, `rU01_0001` and `rT01_0002`. The second one has a full edge at zero first mean. The [negative controls](certificates/CQC/MatrixGuards.lean) reject the individual radius at one and the joint radius at $(0,1)$. These five checks concern the domain of the arithmetic. Positive definiteness requires additional computations.

Run the following from the pinned Lean project with Python 3.10 or later.

~~~sh
lake build CQC.BoundRoute
tmp=$(mktemp -d)
lake env python3 -IB certificates/matrix_replay.py "$tmp/guards"
cmp certificates/matrix-guard-axioms.txt "$tmp/guards/reports.txt"
python3 -IB certificates/matrix_regression.py
~~~

The [rational regression tests](certificates/matrix_regression.py) check 16,000 inclusions at fixed sample points, both signs of the reciprocal, interval division and degenerate cases. They expand the mixed series independently at three arguments and four truncation lengths. They also test the three actual pairs of matrices, replacing a pivot permutation, removing the trial coefficients and changing the leaf count in turn. These tests run outside Lean.

## Kernel proofs on individual rectangles

**rU01_0001.** The [proof](certificates/CQC/MatrixU01At0001.lean) checks both matrices, of orders 5 and 8, with all nine Bernstein controls for each. The rectangle is $[0,1/100] \times [59/160,3/8]$. The conclusion applies at every admissible point with $0<x\le z$ and $x^2+z^2<1$. The [report](certificates/matrix-u01-axioms.txt) covers the exact decision and its transfer to the real matrices.

~~~sh
python3 -IB certificates/matrix_guides.py "$tmp/orders-U01" --group U01 --limit 1
lake env python3 -IB certificates/matrix_replay.py "$tmp/check-U01" \
    --guides "$tmp/orders-U01" --group U01 --index 1 --terms 2 4 4 4
cmp certificates/CQC/MatrixU01At0001.lean "$tmp/check-U01/CQC/MatrixU01At0001.lean"
cmp certificates/matrix-u01-axioms.txt "$tmp/check-U01/reports.txt"
~~~

**rU01_0011.** The [proof](certificates/CQC/MatrixU01At0011.lean) checks both matrices, of orders 5 and 8, with all nine Bernstein controls for each. The rectangle is $[0,1/25] \times [3/8,2/5]$. The conclusion applies at every admissible point with $0<x\le z$ and $x^2+z^2<1$. The [report](certificates/matrix-u01-0011-axioms.txt) covers the exact decision and its transfer to the real matrices.

~~~sh
python3 -IB certificates/matrix_guides.py "$tmp/orders-U01-0011" --group U01 --limit 11
lake env python3 -IB certificates/matrix_replay.py "$tmp/check-U01-0011" \
    --guides "$tmp/orders-U01-0011" --group U01 --index 11 --terms 4 8 8 8
cmp certificates/CQC/MatrixU01At0011.lean "$tmp/check-U01-0011/CQC/MatrixU01At0011.lean"
cmp certificates/matrix-u01-0011-axioms.txt "$tmp/check-U01-0011/reports.txt"
~~~

## What a rejected control means

The [two-dimensional examples](MatrixExamples.lean) use the matrix decision with two pivots. The test checks every coordinate. It rejects a missing pivot, a singular diagonal matrix and the indefinite matrix with diagonal entries one and off-diagonal entries two.

Consider $\operatorname{diag}(1,1+2x^2)$ for $-1\le x\le1$. Its second diagonal entry has Bernstein controls $3,-1,3$ in degree two. The strict test fails at the middle control even though the matrix is positive definite everywhere. On substituting $x=(u-1)/2$ or $x=(u+1)/2$, the second entry becomes

$$
\frac32-u+\frac12u^2\quad\text{or}\quad\frac32+u+\frac12u^2.
$$

The controls are now $3,1,1$ or $1,1,3$. Lean checks both resulting matrices, including all nine controls after extending trivially in the second variable. The theorem `no_gap` proves that every point of the original parameter domain has a representative in one of these two cells with the same polynomial value. Thus failure of a strict test can be resolved without changing the trial or removing any points.

~~~sh
lake build CQC.JetMatrix
lake env lean -s131072 -DwarningAsError=true MatrixExamples.lean > "$tmp/examples.txt"
cmp matrix-examples-axioms.txt "$tmp/examples.txt"
~~~

## Reconstructing a proposal

The [proposal generator](certificates/matrix_guides.py) checks the 125 input digests, copies the paper's C++ checker into a new directory and instruments that copy to report its subdivision and pivot choices. A C++20 compiler is needed for this step. The signs of all the pivots still have to be checked using the interval operations of the intended verifier.

~~~sh
python3 -IB certificates/matrix_guides.py "$tmp/orders" --group U01 --limit 1
python3 -IB certificates/matrix_replay.py "$tmp/proposal" --guides "$tmp/orders" \
    --group U01 --index 1 --terms 2 4 4 4 --generate-only
~~~

The four lengths apply to the two curvature series and to the two orders of the mixed score. Unused lengths can be zero. The default suggestion uses floating point to select lengths. The proof obligation includes the radius test and the exact geometric remainder at those lengths. In particular, a short expansion can result in a failed test. On the tail the direct series can take more terms than the shifted expansion in the paper.

The generated file is `$tmp/proposal/CQC/MatrixU01At0001.lean`. To attempt a full kernel check use a fresh output directory and omit `--generate-only` in the second command, running it under `lake env`. The generated proof uses `decide +kernel`. The interval recurrences are expensive. The reported dependency list and a successful return from Lean are both required. A generated file alone only records the proposed input.

## Independent integer calculation

[Dyadic arithmetic](certificates/jet_reference.py) uses Python integers with unit $2^{43}$. Each bivariate enclosure consists of a quadratic polynomial and an interval bounding its remainder throughout the parameter cell. For each of the two [matrix constructions](certificates/matrix_reference.py), the lower triangle supplies intervals at nine controls. The calculation updates the remaining entries after each pivot by interval subtraction of the Schur term. It rejects a nonpositive lower pivot bound.

~~~sh
python3 -IB certificates/matrix_reference.py "$tmp/orders" --group U01 --limit 1
~~~

When a lower bound is inconclusive, [subdivision](certificates/matrix_refine.py) bisects the longer physical edge and retries both children with the original pivot orders. Descendants leave all the trial coefficients unchanged. To refine an entire group, collect that group without a limit, then run the following.

~~~sh
python3 -IB certificates/matrix_guides.py "$tmp/all-B03" --group B03
python3 -IB certificates/matrix_refine.py "$tmp/all-B03" "$tmp/split-B03" --group B03
python3 -IB certificates/matrix_reference.py "$tmp/split-B03" --group B03
~~~

The two independent calculations and the Lean proof checker have different roles. A positive result of the integer calculation supplies reproducible evidence for a proposed subdivision. No numerical result from Python or C++ is imported as a theorem.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the matrix reduction, Lean proofs, input generators and separate integer calculation, using the coordinated proofs of the comparison inequalities and the recorded data from the [paper](../paper/cover.pdf).
