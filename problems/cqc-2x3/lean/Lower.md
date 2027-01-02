# When one list of rectangles must serve many tests

**For all thirteen pairs of upper bounds, 585 distinct rectangles suffice.** This is the minimum for these tests together, using only the original rectangles and the small triangle. The full 1,753-rectangle region has exactly 48 maximal points. These numbers concern the specified rectangle proof and central triangle.

The [1,049-row extension](Horizon.md) has fourteen tests. The final step reaches the diagonal at $(0.42,0.42)$. The thirteen tests below retain the original selection.

[Explore the thirteen tests](https://nazeeh111.github.io/research/cqc-2x3/#cutoffs) · [Earlier eleven tests](Budget.md) · [The 734-row verification](Reach.md) · [The geometry in Lean](certificates/CQC/FullStaircase.lean)

## A test with two local measurements

Give the qubit outcomes scores $+1$ and $-1$. Let $x$ be the smaller absolute mean and $z$ the larger. For a measurement whose first outcome has probability $p$, the absolute mean is $|2p-1|$.

If $(x,z)=(0.29,0.38)$, row 10 of the following table applies. The earlier 599-row result has no pair of bounds that includes this point. On each of the thirteen regions we have, in bits,

$$
I(Q_A:Q_B)+I(R_A:R_B)+10^{-10}I(Q_A:Q_B)I(R_A:R_B)
\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

The two settings are rank-one orthonormal basis measurements with squared overlaps $1/2$ and $1/3$ within the qubit and qutrit respectively. The estimate allows every density matrix of every rank whose biases pass at least one test.

| Test | Upper bound on $x$ | Upper bound on $z$ | Least number of rectangles |
| ---: | ---: | ---: | ---: |
| 1 | 0.02 | 0.888 | 67 |
| 2 | 0.09 | 0.88 | 202 |
| 3 | 0.12 | 0.83 | 209 |
| 4 | 0.15 | 0.78 | 289 |
| 5 | 0.16 | 0.68 | 192 |
| 6 | 0.195 | 0.6 | 213 |
| 7 | 0.21856131 | 0.4025 | 150 |
| 8 | 0.22641509 | 0.4 | 137 |
| 9 | 0.24231131 | 0.38624999 | 161 |
| 10 | 0.29 | 0.38166666 | 214 |
| 11 | 0.29916666 | 0.35416666 | 190 |
| 12 | 0.30833333 | 0.33583333 | 167 |
| 13 | 0.31749999 | 0.32666666 | 164 |

The list is maximal among simultaneous bounds of positive width for the [chosen 734 addresses](certificates/extended/radial.json) and the central triangle $0\le x\le z\le1/5$. A test that fails says only that this use of the rectangles is inconclusive.

## Why the costs do not add

A lower set contains each ordered pair below any pair it contains. A bound $x\le A$, $z\le B$ defines one, and so does a union of such tests. For a rectangle with left coordinate $a$ and lower coordinate $b$, put $t=\max(a,b)$. The ordered lower corner is $(a,t)$.

A positive-width test requires that rectangle exactly when $a<A$ and $t<B$. At equality neighboring rectangles may cover the shared edge. A strict inequality in both coordinates lets us move a little to the right and up. No other rectangle covers the displaced point. On the axis $x=0$ the proof instead moves vertically, keeping a zero first coordinate. The [lower-set theorem](certificates/CQC/LowerFamilies.lean) proves both necessity and sufficiency, conditional only on coverage by the full list.

Use the **union** of required indices for all thirteen tests. [SharedMinimum](certificates/CQC/SharedMinimum.lean) proves the rule for any finite family with positive ordered limits. [SharedPrice](certificates/CQC/SharedPrice.lean) proves that a budget $n$ is sufficient for the thirteen tests if and only if $585\le n$. It also tests the empty list, the central triangle and duplicate limits. The other 149 rectangles extend coverage for individual pairs outside these tests.

## What the full region looks like

The [barrier test](certificates/CQC/LowerBarriers.lean) retains 47 essential gaps and the height bound $z\le0.9995$. The [horizontal sweep](certificates/CQC/LowerFeasible.lean) proves that the full region contains every ordered point below these limits. The [reverse inclusion](certificates/CQC/FullStaircase.lean) checks the upper corner $(\min(r,h),h)$ of each rectangle clipped at $x=z$, with $r$ the right coordinate and $h$ the top. The two inclusions yield 48 maximal points. The top height on the axis is $0.9995$ and the highest point on the diagonal is $(0.66,0.66)$.

This is a theorem about **where the rectangles reach**. Covering the entire staircase with just these rectangles and the central triangle needs all 1,753. The [shorter sign proof](Budget.md) uses additional analytic regions. The unrestricted physical theorem in Lean still has a finite hypothesis.

## Verification and reproduction

The [path argument](certificates/CQC/AnchorPath.lean) derives all simultaneous tests from a certified sequence of omitted addresses. [AnchorAdvance](certificates/CQC/AnchorAdvance.lean) applies it to the 734-row selection. Its physical theorem takes those 734 paired decisions as a premise. The [separate numerical proof](certificates/extended/CQC/ExpandedRows.lean) provides them. The checker compares both literal lists and all 734 pairs. No new claim about the status of the numerical work follows from counting rectangles.

From this directory with Python 3.11 or later, check the source data, frontiers and declaration reports.

~~~sh
python3 -IB certificates/reach/match.py
python3 -IB certificates/lower_project.py --check
~~~

To reconstruct the complete source graph in a new directory, use the pinned Lean 4.19.0 project. Preparing the graph verifies the prior source manifest. Building the numerical proof is substantially more expensive than checking that manifest.

~~~sh
out="$(mktemp -d)/proof"
python3 -IBu certificates/expanded_project.py --prepare "$out"
python3 -IBu certificates/lower_project.py --extend "$out"
cd "$out"
shasum -a 256 -c lower-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.SharedPrice CQC.ExpandedRelease
~~~

[Named dependencies](certificates/lower-axioms.txt) cover the eight added modules. The [kernel replay](certificates/lower-replay.txt) checked 110 declarations, including 86 theorems, in four groups with zero skipped and zero repeated declarations. The 49 named reports use only standard Lean axioms. Imported libraries are prerequisites.

Nazeeh Abdul-Hadi directed the research. The physical proof session of OpenAI Codex developed the lower-set criterion, the thirteen and forty-eight maximal points, the shared costs and the formal proofs. The numerical proof session assembled and verified the 734 paired decisions used in the application.
