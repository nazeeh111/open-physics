# What the all-rank Lean statements say

[The theorem in the paper](../paper/cover.pdf) · [The fixed comparisons](FixedComparisons.md) · [The final finite test](Table.md) · [Reproduction program](certificates/physical_replay.py)

All statements start with the same experiment. The state is a positive semidefinite complex matrix of order six with trace one. The four local measurement bases are unitary. Within each party the squared overlaps are $1/2$ on the qubit and $1/3$ on the qutrit. One experiment uses the first pair of bases and a separate experiment uses the second pair. The two joint tables give the two classical mutual informations.

The [positive-support formulation](Support.md) measures information in bits. It sums over occupied cells and positive eigenvalues. A positive cell makes both its marginals positive. A zero eigenvalue contributes zero by continuity. No eigenvalue threshold or full-rank assumption occurs in the statements.

The [734-row theorem](Reach.md) proves the sign and equality cases on the entire row union and the central triangle. The [purity criterion](certificates/extended/CQC/ExpandedRelease.lean) needs no finite hypothesis when $\operatorname{Tr}(\rho_A^2)\le38401/64000$. The [327-row theorem](CheckedRows.md) and [26-row theorem](Filled.md) cover subsets. The [seven-rectangle theorem](SevenRegions.md) extends the first three results below. Three of the additional rectangles have a uniform positive relative gap. The seventh includes a fair readout on its left edge.

## Reading the first three rectangles

Give the two qubit outcomes scores $+1$ and $-1$. Take the absolute values of the two mean scores and call the smaller one $x$ and the larger one $z$. For example, an outcome probability of $0.505$ gives an absolute mean of $0.01$.

The shaded rectangles below are three cases in which Lean checks the whole argument. A point fixes the two absolute means. The proof covers every state and basis choice compatible with those means.

![Three closed rectangles. Rows 1272 and 1282 touch at z equal to three eighths. Row 1273 occupies a lower strip.](row-map.svg)

The row numbers are addresses in the calculation. They do not indicate distance in the picture. The white space shows what these three rows leave out. Other [regional theorems](Cover.md) apply elsewhere.

For example, take probabilities $0.505$ and $0.6275$ for the two positive outcomes. The absolute means are $|2(0.505)-1|=0.01$ and $|2(0.6275)-1|=0.255$. This is inside the lower rectangle. For these means, the conclusion holds for every compatible pure state and every compatible mixture.

### The first rectangle

The theorem [first_rectangle](certificates/CQC/FirstRegion.lean) proves the inequality whenever

$$
0\le x\le 1/100,\qquad 59/160\le z\le 3/8 .
$$

This includes every state at the specified means, even on the four edges and at the corners. There is no restriction on the unmeasured qubit coordinate or the spectrum of the joint state. The only restrictions beyond the experiment are these two intervals.

Let $G_2$ denote the quantum mutual information minus the sum of the two measured mutual informations, in bits. Equality holds for products and for [exact records in either setting](../README.md). For a record, one setting reads all the available mutual information and the other reads none.

Let $a^2,b^2$ be the variances of the two conditional qubit means, in the same order as $x,z$. For each setting, condition on the qutrit outcome in that setting. The verified estimate throughout the rectangle is

$$
 (\ln 2)\,G_2 \ge \frac{z^2a^2+x^2b^2}{400\,000\,000}.
$$

The factor $\ln 2$ converts bits to natural units. [The closed-edge proof](CQC/ClosedAxis.lean) also gives this estimate at $x=0$. When $x>0$, the [fixed-mean approximation](ClosedEntry.md) preserves both signed means. At $x=0$, one can approach from inside the rectangle while leaving the larger signed mean fixed. For a qutrit outcome with joint probabilities $p_+,p_-$, the contribution to the conditional second moment is at most the column mass,

$$
 0\le \frac{(p_+-p_-)^2}{p_++p_-}\le p_++p_- .
$$

This formula is used only for a positive denominator. The bound gives a continuous extension by zero at an empty column.

[The local audit](certificates/physical-first-axioms.txt) includes the inequality, equality cases, lower bound and bound relative to the quantum mutual information. The proof uses the [two orders and both matrices for the first entry](VerifiedU01.md) together with [all 77 fixed comparisons](certificates/CQC/RectProved.lean).

### What the second rectangle adds

The [theorem on the union](certificates/CQC/RegionalRelease.lean) adds the rectangle $0\le x\le1/25$, $3/8\le z\le2/5$. The two rectangles share part of the line $z=3/8$. Here is the exact union.

| Smaller absolute mean | Allowed larger absolute mean |
|---|---|
| $0\le x\le 1/100$ | $59/160\le z\le2/5$ |
| $1/100<x\le 1/25$ | $3/8\le z\le2/5$ |

For example, $x=1/50$ and $z=3/8$ lie in the second row. With the same $x$, the value $z=37/100$ is below the region. The [selection proof](certificates/CQC/VerifiedEleven.lean) keeps track of that step in the boundary.

The theorem `two_rectangles` gives the inequality in bits. The theorems `Eleven.classified` and `Eleven.lower_bound` give the equality criterion and the same variance bound with denominator $400\,000\,000$ on the entire union, including its edges and every rank. The [regional dependency report](certificates/physical-region-axioms.txt) covers these three results.

### The separate lower rectangle

The [third row proof](certificates/CQC/ThreeRows.lean) adds

$$
  0\le x\le 1/50,\qquad 1/4\le z\le 21/80.
$$

This rectangle is separated from the first two by a gap in $z$. The [coordinate proof](certificates/CQC/RowRegion.lean) selects one of the three rows and checks the endpoints as exact fractions. In particular, it never fills the gap by interpolation.

The theorem `three_rectangles` gives the inequality in bits on the union. The theorem `Concrete.classified` gives the variance bound above, the inequality and the equality criterion together. Neither theorem assumes that an arithmetic check succeeded. The [declaration reports](certificates/three-axioms.txt) list their dependencies.

## The whole state space

[Theorem from_table](certificates/CQC/GlobalRelease.lean) removes the restrictions on $x,z$ and adds one finite hypothesis.

~~~lean
CQC.Cover.Boxes.Recorded.Concrete.passed = true
~~~

The Boolean on the left has no arguments. It refers to particular stored integers and strings through the definitions in [ArchiveTable](certificates/CQC/ArchiveTable.lean). The [reduction](Table.md) accounts for all 1,753 rectangles. Success on a single row also gives a theorem for every state in the corresponding rectangle. The theorem for the whole state space uses the other proof regions as well.

**The remaining Lean task is to prove that equality.** The [earlier theorem `Concrete.outside_seven`](certificates/CQC/SevenRows.lean) removes 72, 1023, 1272, 1273, 1282, 1297 and 1298. The [combined proof](Combined.md) adds 14 more and the [strip extension](Filled.md) adds another five. The [first assembly](Hosted.md) includes those 26 and 301 others. The [599-row proof](Selection.md) adds 272 more. The [734-row release](Reach.md) adds another 135, leaving 1,019 addresses. The [matrix calculations](MatrixArchive.md) and [disk calculations](DiskArchive.md) have passed using independent integer programs. A successful program execution does not give a Lean proof of its return value. The [global audit](certificates/physical-table-axioms.txt) checks the implication. The hypothesis is visible in the theorem statement. It is never introduced as an axiom.

## Reproduction

Run from this directory with Lean 4.19.0 and the pinned mathlib. The following setup includes dependencies for all three applications. Use new output directories. The full calculation needs substantial time and disk space.

~~~sh
lake build CQC.GramLift CQC.WeylPattern CQC.WeylCatalogProof
lake build CQC.WeylBandProof CQC.WeylLarge CQC.TileTarget
lake build CQC.WeylRecords CQC.WeylSquareCheck CQC.CapClassification CQC.ClosedSmall
lake build CQC.TileLeaves CQC.CornerResidual CQC.FifthRest CQC.LastTests CQC.MatrixEntry
lake build CQC.RectangleWitness CQC.VisitIndex CQC.ExplicitBits CQC.ClosedAxis
lake build CQC.DiskCollection CQC.OutputCheck
out=$(mktemp -d)
lake env python3 -IB certificates/physical_replay.py "$out/first" --scope first
lake env python3 -IB certificates/physical_replay.py "$out/region" --scope region \
  --catalogue "$out/first/catalogue"
lake env python3 -IB certificates/physical_replay.py "$out/table" --scope table \
  --catalogue "$out/first/catalogue"
~~~

The three scopes use 219 modules for the first rectangle, 223 for the adjoining pair and 586 for the implication on all states. The catalogue option reuses only checked Lean source for the fixed comparisons. Omitting it regenerates that source independently. The driver compiles the modules and compares all dependency reports. The option `--generate-only` stops after preparation. Numerical execution is a separate [command](Table.md#reproduction).

To reproduce the theorem about all three rectangles, keep the same catalogue and use a new directory.

~~~sh
lake env python3 -IB certificates/interval_replay.py "$out/three" 1272 1274 \
  --states --catalogue "$out/first/catalogue"
~~~

The interval includes 1272 and 1273. The option `--states` also imports the proof for 1282 and applies the three results to physical states. The program prepares 602 modules with 5,867 expected dependency reports. We checked the release in stages and matched the regenerated sources and individual Lean reports in dependency order. A single clean build of all 602 modules remains unverified.

For all seven cases, use the [combined proof and replay instructions](SevenRegions.md#reproduction).

Nazeeh Abdul-Hadi directed this investigation. OpenAI Codex developed the analytic reductions, certificate generators, Lean proofs, independent calculations and replay checks in coordinated sessions. The [prior-work note](../PRIOR.md) distinguishes the mathematical preprint, catalogue review and subsequent Lean work.
