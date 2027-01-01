# The 327 rectangles checked together in Lean

[Purity theorem](CheckedRows.md) · [Theorem source](certificates/hosted/RestoredRows.lean) · [Successful build](https://github.com/nazeeh111/open-physics/actions/runs/53086465131) · [Full preprint](../paper/cover.pdf) · [Reproduce the smaller region](Filled.md)

**Larger verification.** The [599-row proof](Selection.md) includes this entire list and reaches qubit purity $0.56412823667516485$. The counts below refer to the earlier 327-row proof.

The preprint gives a computer-assisted proof for all qubit–qutrit states. Its Lean formalization has one finite test left. A single [Lean 4.19.0 build](https://github.com/nazeeh111/open-physics/actions/runs/53086465131/job/164387888201) checks both inequalities at **327 distinct addresses** and joins them in one theorem. Subtracting these addresses from the 1,753 in the original table leaves **1,426**.

A [second build](https://github.com/nazeeh111/open-physics/actions/runs/53112064691) verifies the sign and equality conditions on the whole union. It proves the inequality for **all choices of bases** when Alice’s two eigenvalues lie between 0.34 and 0.66. The [seven-page paper](../paper/rows.pdf) includes a diagram of all 80 central rectangles and an entangled example. The [proof and reproduction guide](CheckedRows.md) gives the exact purity threshold.

Each address identifies a closed rectangle, including its edges. Give Alice’s outcomes the scores $+1$ and $-1$. If her first outcome has probabilities $p$ and $q$ in the two settings, use

$$
 x=\min(|2p-1|,|2q-1|),\qquad z=\max(|2p-1|,|2q-1|).
$$

![Two grayscale plots of ordered qubit means. The right panel enlarges the lower part of the domain. A black outline marks 80 adjoining rectangles, including the point where four of the darker rectangles meet.](hosted-regions.svg)

The picture shows one part of the proof. Other [analytic cases](Cover.md) include a fair qubit readout, the small square and a cap near a deterministic outcome. No percentage of states follows from counting rows.

## Read the proof

* [`RestoredRows.checked`](certificates/hosted/RestoredRows.lean) pairs the matrix and disk decisions **at the same address**. `size` and `distinct` check the length and absence of duplicates. `remaining` states that the original test passes exactly when every address outside this list passes.
* The [80-row theorem](certificates/hosted/ClosedRows1272To1352.lean) joins addresses 1272 through 1351. The right endpoint in `Segment 1272 1352` is excluded. The underlying rectangles are closed. Their union is $0\le x\le 0.16$, $0.25\le z\le 0.50$.
* [`classified_at_row`](certificates/CQC/GlobalRelease.lean) is the implication from a successful row to the physical inequality and equality classification at every rank. It also gives a variance estimate. For the [26-row subcover](Filled.md), [`MeasurementStatement.filled`](certificates/CQC/FilledRegion.lean) states the product bound directly for the measured probabilities and spectral entropies in bits.

For example, $p=0.52$ and $q=0.675$ give $(x,z)=(0.04,0.35)$. Four rows apply, namely 1280, 1281, 1296 and 1297. Each proves a bound on an entire rectangle. The [two-signal example](Preparation.md) shows why the measurements may leave the quantum mutual information undetermined even at a fixed point.

## Check the evidence

The table below counts disjoint contributions to this particular build.

| Contribution | Distinct rows |
|---|---:|
| [Earlier combined proof](Combined.md) | 21 |
| [Rows 1292–1296](Filled.md) | 5 |
| Rows 1299–1301 from the parallel work | 3 |
| [Earlier Linux assembly](https://github.com/nazeeh111/open-physics/actions/runs/53080406747) | 298 |
| **Union checked together** | **327** |

The [128-row](https://github.com/nazeeh111/open-physics/actions/runs/53034346759) and [179-row](https://github.com/nazeeh111/open-physics/actions/runs/53052584373) intermediate builds are included in the 298. A row with only one successful test contributes nothing to the count. The 80-row theorem and the 26-row theorem cover subsets of the 327.

The two saved source files are byte-for-byte reconstructions of the aggregate inputs compiled in the [pinned build](https://github.com/nazeeh111/open-physics/tree/fa9fd1b391ef8849224f41a7b87fbc91c607ac51/problems/cqc-2x3/lean/certificates). The job printed their SHA-256 digests along with the dependency reports. The build regenerated the missing objects, imported the checked modules, and ran Lean on the joins. The reports for the resulting theorems list only standard logical axioms.

| File | SHA-256 of the source |
|---|---|
| `RestoredRows.lean` | `3a79e60e8d45e083bd8ad0d4f3e924434b431d640c00545f824f17cef3f27737` |
| `ClosedRows1272To1352.lean` | `33318e23efa498cec4a3ed049b37764763e12a2f7fe5518ad1651ceab3bd5168` |

From this Lean directory, run the following command with Python 3.11 or later.

~~~sh
python3 -IB certificates/hosted_map.py
~~~

The [checker](certificates/hosted_map.py) matches both digests, every pair of proof names, the ordered list, the four-way corner, the 80-row union and the diagram. Add `--write` to regenerate the SVG. This command checks the geometry and source identities only.

The aggregate imports hundreds of generated modules. To inspect how to reconstruct them, see the [source archive and generator](https://github.com/nazeeh111/open-physics/blob/fa9fd1b391ef8849224f41a7b87fbc91c607ac51/problems/cqc-2x3/lean/certificates/row_snapshot.py), the [clean reconstruction program](https://github.com/nazeeh111/open-physics/blob/fa9fd1b391ef8849224f41a7b87fbc91c607ac51/problems/cqc-2x3/lean/certificates/rebuild_rows.py) and the [exact hosted assembly](https://github.com/nazeeh111/open-physics/blob/fa9fd1b391ef8849224f41a7b87fbc91c607ac51/problems/cqc-2x3/lean/certificates/sector_replay.py). The hosted job reused compiler objects. The [26-row driver](Filled.md#reproduction) builds its prerequisites from the documented sources without those hosted caches.

Nazeeh Abdul-Hadi selected the problem and directed the research. OpenAI Codex developed the proofs in two coordinated sessions. The parallel verification effort contributed the hosted reductions, the first 80-row assembly and the [earlier four-page note on relative loss](https://github.com/nazeeh111/open-physics/blob/d7806aa31543de0fb9b8d605e4fa0f15ae13edbe/problems/cqc-2x3/paper/rows.pdf). The companion effort supplied the five-row extension, the fixed-data proof, the independent source comparison and this map. Both builds use the [same inequality and measurement conventions](../README.md). External peer review is pending.
