# Where the two measurements leave a gap

[Unrestricted preprint](../paper/cover.pdf) · [Original verification note](https://github.com/nazeeh111/open-physics/blob/14cc33c5a2e43307737b53da475c5749d53b1f51/problems/cqc-2x3/paper/verification.pdf) · [Rank-two example](Band.md) · [Measurement theorem](certificates/CQC/StripUnion.lean) · [Run the checks](#reproduction)

**Earlier stage.** This page reproduces the 21-row argument. The [26-row proof](Filled.md) includes these rectangles, fills the intervening strip and is part of the [327-row result](Hosted.md).

**Two probabilities locate the state in this picture.** Let $p$ and $q$ be the probabilities of Alice's first outcome in her two bases. Score the outcomes $+1,-1$ and sort the absolute means,

$$
 x=\min(|2p-1|,|2q-1|),\qquad z=\max(|2p-1|,|2q-1|).
$$

The two Bloch axes are perpendicular, so $x^2+z^2\le1$. The other Bloch coordinate can be nonzero. The colored rectangles below give a test that works for all complex density operators of every rank, with arbitrary qutrit marginal. As in the [original question](../README.md), the bases are rank-one projective and the squared local overlaps are $1/2$ and $1/3$.

![Nineteen adjoining rectangles and two separate ones in the sector of ordered means. The three colors identify the proof stages.](combined-regions.svg)

For instance, $p=0.52$ and $q=0.675$ give $(x,z)=(0.04,0.35)$. Rows 1280, 1281 and 1297 all apply. Each row covers its entire closed rectangle, including the marked point. Uncolored points may be covered by [other Lean proofs](Cover.md).

## The statement in bits

Write $I_X$ for the classical mutual information in the setting of smaller absolute mean and $I_Z$ for the other. Each uses Bob's matching outcome. Define the gap before either measurement by

$$
 G=S(\rho_A)+S(\rho_B)-S(\rho_{AB})-I_X-I_Z .
$$

The theorem [MeasurementStatement.combined](certificates/CQC/StripUnion.lean) gives

$$
 \boxed{G\ \ge\ \frac{I_X I_Z}{6\,400\,000\,000}}
$$

whenever **at least one row of this table** applies. These five sets describe exactly the union of the 21 rectangles. The first three sets overlap.

| Smaller absolute mean $x$ | Larger absolute mean $z$ |
|---|---|
| $0\le x\le0.16$ | $0.25\le z\le0.2625$ |
| $0\le x\le0.04$ | $0.25\le z\le0.40$ |
| $0\le x\le0.08$ | $0.35\le z\le0.40$ |
| $0.26218159\le x\le0.26615565$ | $0.27666666\le z\le0.28333333$ |
| $0\le x\le0.03642342$ | $0.92810368\le z\le0.93184229$ |

Every decimal here denotes an exact rational. A positive cell has two positive marginal probabilities. [The formulas](certificates/CQC/MeasurementStatement.lean) sum only over positive cells and positive eigenvalues, using $0\log 0=0$ by continuity. In particular the bound makes sense even if one measurement reveals no information.

The same file that proves the bound also proves the sign and [classifies equality](../README.md#when-does-equality-hold) in the original inequality. When $x>0$ only products have $G=0$. When $x=0$ a setting can instead recover a classical record exactly. The [worked example](Band.md) shows the effect of changing Alice's bases on one rank-two state.

## Why the product appears

Let $a^2$ be the variance of Alice's conditional mean in the first setting, with Bob's outcome as the conditioning variable. Define $b^2$ analogously for the other setting. Write $k=1/400\,000\,000$. The [regional proof](certificates/CQC/StripRegion.lean) gives

$$
 (\ln 2)G\ \ge\ k(z^2a^2+x^2b^2).
$$

For a binary marginal of signed mean $m$ and a conditional law of signed mean $t$, the relative entropy in natural units is at most $(t-m)^2/(1-m^2)$ when $|m|<1$. Indeed $\ln u\le u-1$ bounds relative entropy above by the sum of the squared changes in the two probabilities divided by their original probabilities. Averaging over Bob and multiplying by $1-m^2$ gives the [closed variance bound](CQC/StripWeights.lean). When $|m|=1$ the multiplied inequality holds directly. Empty columns have weight zero.

Thus, with information in bits,

$$
 \begin{aligned}
 G &\ge k\left[z^2(1-x^2)I_X+x^2(1-z^2)I_Z\right]\\
   &\ge k\left[z^2(1-x^2)+x^2(1-z^2)\right]I_X I_Z .
 \end{aligned}
$$

The second line uses $0\le I_X,I_Z\le1$, since Alice reads one bit. Throughout the table $z\ge1/4$. When $z^2\le1/2$, the bracket is $z^2+x^2(1-2z^2)\ge1/16$. Otherwise $x^2\le1-z^2$ gives a lower bound of $1-2z^2+2z^4\ge1/2$. This proves the stated coefficient. The argument never divides by either mutual information.

## What has been proved in Lean

An address is the zero-based index of a row of the [finite table](Table.md). Each address carries a matrix test and a test on the disk of possible conditional means. Both must pass on the data of that same row.

| Proof stage | Newly counted addresses | Distinct total |
|---|---|---:|
| [First seven](SevenRegions.md) | 72, 1023, 1272, 1273, 1282, 1297, 1298 | 7 |
| [Band proof](Band.md) | 1274–1277, 1288 | 12 |
| [Combined proof](certificates/CQC/StripUnion.lean) | 1278–1281, 1289–1291, 1306, 1331 | 21 |

The [geometry proof](certificates/CQC/StripAtlas.lean) reads each rectangle at its address. The [assembly](certificates/CQC/StripGroup.lean) reuses the earlier decisions. Row 1281 combines the [first](certificates/CQC/StripLeft.lean) and [second](certificates/CQC/StripRight.lean) parts of its matrix test with the [disk decision](certificates/CQC/ProofDisk1281.lean) from the other development. A separate [map check](certificates/combined_map.py) compares membership in the two unions on every open cell, edge and vertex of their common grid, using integer coordinates.

**Residual at this stage.** The theorem `Combined.remaining` is an equivalence. The original test passes if and only if both tests pass on every address outside the selected set. The [cardinality proof](certificates/CQC/StripAtlas.lean) gives exactly **1,732 addresses**. The [computer-assisted paper](../paper/cover.pdf) covers the full state space. The [independent integer calculations](Table.md) and the [compiled disk calculations](DiskArchive.md) cover the entire archive. Those results do not discharge this hypothesis in Lean. A declaration can depend only on the standard Lean axioms and still have an explicit hypothesis.

## Reproduction

Use the [pinned project](README.md#reproduction), Lean 4.19.0, Python 3.11 or later and a POSIX filesystem. Start in this directory. The following commands build the ordinary imports and prepare the regional proof in a new directory. The [driver](certificates/combined_replay.py) checks the order, the expected reports and the diagram.

~~~sh
lake build CQC.CapClassification CQC.ClosedAxis CQC.DiskCollection CQC.ExplicitBits \
  CQC.FairBudget CQC.OutputCheck CQC.RectangleWitness CQC.VisitIndex \
  CQC.WeylBandProof CQC.WeylCatalogProof CQC.WeylLarge
out=$(mktemp -d)
python3 -IB certificates/combined_replay.py "$out/region" --generate-only
python3 -IB certificates/test_combined.py "$out/region"
~~~

To compile the prepared proof, use the same local directory under Lake. This can take substantial time and storage. After an interruption the same command rechecks the completed receipts before continuing.

~~~sh
lake env python3 -IB certificates/combined_replay.py "$out/region" --resume
~~~

For a clean run without reusing local outputs, omit both `--generate-only` and `--resume` and give a new directory. The `--catalogue` option accepts a directory of previously generated, digest-checked comparison sources under `CQC`. Use regular files. Receipts are local build records and are never imported as Lean proofs.

| Scope | Modules in the plan | Published declaration reports |
|---|---:|---:|
| [Readout and earlier prerequisites](Readout.md) | 719 | 6,264 |
| Plus the band and measurement statement | 738 | 6,311 |
| Plus the 21-row theorem | 773 | 6,410 |
| Including the optional `--cross-check` | 787 | 6,453 |

Verification was performed in stages. The 35 added modules and the 14 optional modules compiled with warnings treated as errors. The [main import](certificates/CombinedAudit.lean) and [overlapping route](certificates/ParallelAudit.lean) request [99](certificates/combined-axioms.txt) and [43](certificates/parallel-axioms.txt) reports respectively. The second route rechecks some decisions independently and contributes no additional addresses.

### Continuing the finite proof

The [interval generator](certificates/remaining_rows.py) reuses all 21 completed rows. Its ranges are half-open lists of integer addresses. The following **prepares** the full calculation. It does not run Lean.

~~~sh
python3 -IB certificates/combined_replay.py "$out/all" --interval 0 1753 \
  --catalogue "$out/region/catalogue" --generate-only
~~~

This plan requests 3,464 new decisions, 110 blocks and two concluding modules. An interval shorter than the full table retains a hypothesis for all addresses outside both the interval and the verified set. We checked the three generated modules for `--interval 1272 1283` in Lean against the existing imports. All eleven addresses in that example already have proofs. A complete schedule is different from a completed reduction.

Nazeeh Abdul-Hadi selected the problem and directed the research. OpenAI Codex developed the proofs, computations, examples and exposition in coordinated sessions. The [earlier work](../PRIOR.md) and the [verification note with source](../paper/arxiv/verification.tar.gz) document the other contributions and their scope. External peer review is pending.
