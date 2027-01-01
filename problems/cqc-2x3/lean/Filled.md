# A larger region with an unconditional Lean proof

[Theorem in measurement probabilities](certificates/CQC/FilledRegion.lean) · [How to check it](#reproduction) · [Full problem](../README.md)

Take the probability of Alice's first outcome in each setting and call the results $p,q$. Sort the two absolute mean scores,

$$
 x=\min(|2p-1|,|2q-1|), \qquad z=\max(|2p-1|,|2q-1|).
$$

If $(x,z)$ lies in any one of the four rows below, then the following bound holds **at every rank** in bits.

$$
S(\rho_A)+S(\rho_B)-S(\rho_{AB})-I_Q-I_R
\ \ge\ \frac{I_Q I_R}{6\,400\,000\,000}.
$$

The measured mutual informations $I_Q$ and $I_R$ are computed from the two classical outcome tables, one for each matched setting. The only assumptions are a positive semidefinite joint matrix of trace one on $\mathbb C^2\otimes\mathbb C^3$ and rank-one projective bases with squared overlaps $1/2$ and $1/3$ on the respective parties.

| Smaller absolute mean $x$ | Larger absolute mean $z$ |
|---|---|
| $[0,0.08]$ | $[0.25,0.40]$ |
| $[0,0.16]$ | $[0.25,0.2625]$ |
| $[0.26218159,0.26615565]$ | $[0.27666666,0.28333333]$ |
| $[0,0.03642342]$ | $[0.92810368,0.93184229]$ |

All bounds are exact rationals. The first two rectangles overlap. Every edge and vertex is included.

![Twenty-four adjoining rectangles form two intersecting bands. The enlarged portion and two isolated rectangles in the sector of possible qubit means are shown in grayscale.](filled-regions.svg)

## Reading the figure

For instance, take $p=0.52$ and $q=0.675$. The means are $(0.04,0.35)$. Four distinct proofs apply there, at the shared corner of rows 1280, 1281, 1296 and 1297. Moving to $(0.06,0.34)$ leaves just row 1296. Many states can have the same pair of means. The [fixed-table example](Preparation.md) even keeps every entry of both probability tables constant.

The [preceding result](Combined.md) covered 21 addresses. The five additional rows fill a vertical strip between $x=0.04$ and $x=0.08$.

| Address | Closed interval for $z$ |
|---:|---|
| 1292 | $[0.2625,0.275]$ |
| 1293 | $[0.275,0.2875]$ |
| 1294 | $[0.2875,0.30]$ |
| 1295 | $[0.30,0.325]$ |
| 1296 | $[0.325,0.35]$ |

Each address requires a matrix estimate on the full rectangle and a scalar estimate on the conditional disk. Both are checked by kernel reduction at that address. The [geometric argument](certificates/CQC/FilledGeometry.lean) combines the five checks with the earlier proofs. The [application](certificates/CQC/FilledRegion.lean) supplies the interval of rows and proves `MeasurementStatement.filled`. The theorem `Filled.relative` bounds the fraction of quantum information that the two measurements miss. Put

$$
 r=\frac{x^2(1-z^2)}{400\,000\,000}.
$$

The gap is at least $r/(1+r)$ times the quantum mutual information. This can give a positive bound even when one table carries no information.

The theorem `Filled.classified` also gives the [classification of zero gap](../paper/cover.pdf) there. When both qubit means are nonzero, equality forces a product state. If one mean is zero, one of the two settings can reveal the whole quantum mutual information carried by a classical record. The record may be noisy. Empty columns and zero eigenvalues contribute zero, using [sums over the positive terms](certificates/CQC/MeasurementStatement.lean).

**How this fits the larger proof.** The [327-row assembly](Hosted.md) includes these 26. The [599-row extension](Selection.md) leaves 1,154 in its residual test.

**Unrestricted theorem.** The [preprint](../paper/cover.pdf) gives a computer-assisted proof for every state. In Lean, `Filled.remaining` proves an equivalence between the finite hypothesis of the global theorem and success on exactly **1,727 other addresses** when using this component alone. This count follows from `count_remaining`. It counts rows of this particular test. Other [unconditional analytic cases](Cover.md) can cover states outside the diagram.

## Reproduction

Run in the [pinned Lean 4.19.0 project](README.md#reproduction) with Python 3.11 or later and a POSIX filesystem. The build uses substantial time and disk space. The commands below prepare the imports, regenerate the proof inputs, and check the schedule and map.

~~~sh
lake build CQC.CapClassification CQC.ClosedAxis CQC.DiskCollection CQC.ExplicitBits \
  CQC.FairBudget CQC.OutputCheck CQC.RectangleWitness CQC.VisitIndex \
  CQC.WeylBandProof CQC.WeylCatalogProof CQC.WeylLarge
out=$(mktemp -d)
python3 -IB certificates/filled_replay.py "$out/region" --generate-only
python3 -IB certificates/test_filled.py "$out/region"
~~~

Build or resume the proof under Lake with the same local output directory.

~~~sh
lake env python3 -IB certificates/filled_replay.py "$out/region" --resume
~~~

The [driver](certificates/filled_replay.py) expects 788 modules and 6,438 reports. It extends the [earlier schedule](Combined.md#reproduction) by 13 generated modules for the five addresses and two for the region. The reports are available for the [five rows](certificates/five-axioms.txt) and the [whole region](certificates/filled-axioms.txt). Each file contains 14 entries. Verification was performed in stages. A separate replay checked the proofs that join the rows and apply them to the measurement inequality. The [diagram generator](certificates/filled_map.py) checks the union on every vertex, open edge and open cell of the common grid. Regenerating the schedule or the diagram performs no numerical proof in Lean.

Nazeeh Abdul-Hadi selected the problem and directed the research. OpenAI Codex developed the proofs, checks and exposition. The 26 addresses include the work of both coordinated sessions on the [first seven](SevenRegions.md), [band](Band.md) and [combined proof](Combined.md).
