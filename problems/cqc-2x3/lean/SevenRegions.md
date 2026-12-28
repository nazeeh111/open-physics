# Seven closed rectangles at every rank

[Theorem in bits](certificates/CQC/SevenRows.lean) · [The first six rectangles](SixRegions.md) · [Global proof in the preprint](../paper/cover.pdf) · [Remaining Lean calculation](Table.md)

Alice measures one of two qubit observables. Give the outcomes values $+1$ and $-1$. If the probability of the first outcome is $p$, the absolute mean is $|2p-1|$. Sort the two absolute means as $x\le z$.

For example, probabilities $0.51$ and $0.965$ give $(x,z)=(0.02,0.93)$. This point lies in the seventh rectangle. The proof applies to every density matrix with those two means. It covers pure and mixed states, complex bases and vanishing outcome probabilities.

![A closed rectangle in the two means. A separate interval computation uses 26 cells, with the last eighth enlarged.](tail-cells.svg)

**Panel A** shows the exact range of qubit means in row 1023 of the archive, counting from zero. It is the record `T02_0008`.

$$
 0\le x\le 0.03642342,\qquad
 0.92810368\le z\le 0.93184229 .
$$

**Panel B** shows a different domain. The variable $u=x/0.03642342$ locates a state horizontally in panel A. The variable $\xi$ is the horizontal argument in the [auxiliary disk inequality](DiskChecks.md). It ranges over $[-1,1]$ even for a fixed pair of means. Every cell keeps the full interval in $z$. The proof treats the other disk coordinate analytically. Blue and gold distinguish the two estimates used away from and near the point where the supporting function touches the entropy.

## The combined result

Use squared overlaps $1/2$ on the qubit and $1/3$ on the qutrit. Let $G$ be quantum mutual information minus the two classical mutual informations, in bits. For each qubit observable, take its conditional mean given the matched qutrit outcome. Let $a^2$ and $b^2$ be the variances of those means, in the order $x,z$. A column of probability zero contributes zero.

On the union of panel A and the [six earlier rectangles](six-regions.svg), the theorem [`on_seven`](certificates/CQC/SevenRows.lean) gives

$$
  (\ln 2)G\ge \frac{z^2 a^2+x^2 b^2}{400\,000\,000}.
$$

The equality states for $G=0$ are products and [classical records recovered by one setting](../README.md#when-does-equality-hold). The proof includes $x=0$. At this edge a nonproduct record can have zero gap. For instance, prepare the same basis label on both systems with probabilities $0.965$ and $0.035$, using two of Bob's three basis vectors. The complementary table is uniform and the first measurement recovers the binary entropy of the label. The third column in the first table is empty.

The theorem [`seven_rectangles`](certificates/CQC/SevenRows.lean) states the inequality directly for complex matrices of trace one and the four basis matrices. The [support convention](Support.md) omits the logarithms of zero probabilities and eigenvalues.

## How one entry is proved

1. The [matrix calculation](certificates/CQC/MatrixT02At0008.lean) uses matrices of orders four and six. The [identification](certificates/CQC/AddressT02At0008.lean) checks the four series lengths and all eighteen pivot orders against the original entry.
2. The [disk parser](certificates/CQC/SplitT02At0008.lean) reads the complete archived string. Two cuts in $u$ and 23 cuts in $\xi$ give 26 leaves. Thirteen smaller proofs, from [part 00](certificates/CQC/SplitT02At0008Part00.lean) to [part 12](certificates/CQC/SplitT02At0008Part12.lean), check those leaves. The [joining proof](certificates/CQC/DiskPairT02_0008Back.lean) keeps every child on its own half of the parent interval.
3. For this type of rectangle the [rule](certificates/CQC/DiskPairT02_0008.lean) needs only the reverse direction. Lean checks the type and the [direction at this address](certificates/CQC/AtDiskT02_0008.lean). The [two results](certificates/CQC/TwinT02_0008.lean) refer to the same entry. [Coordinates](certificates/CQC/TailRegion.lean) and the [all-rank argument](certificates/CQC/ClosedSampleT.lean) then give the information bound.

The proof now includes at least one entry of each of the three types in the cover. The equivalence `outside_seven` removes exactly 72, 1023, 1272, 1273, 1282, 1297 and 1298 from the global test. **1,746 addresses remain in Lean.** The [independent integer programs](Table.md) passed on all 1,753. The unrestricted Lean theorem still assumes that the table passes.

## Reproduction

Use the Lean 4.19.0 [project setup](PhysicalReplay.md#reproduction) and its pinned dependencies. Run from this directory with fresh output paths. The second call includes the all-rank deductions.

~~~sh
out=$(mktemp -d)
lake env python3 -IB certificates/seven_replay.py "$out/selected"
lake env python3 -IB certificates/seven_replay.py "$out/physical" --states
python3 -IB certificates/tail_map.py "$out/physical"
~~~

The [driver](certificates/seven_replay.py) reconstructs the inputs and checks the figure. Pass `--generate-only` to stop before compiling. With `--states`, the option `--catalogue PATH` accepts a previously checked set of comparison sources. The [figure verifier](certificates/tail_map.py) reads the coordinates back as rational numbers and checks the total area and disjoint interiors.

| Scope | Prepared modules | Expected declaration reports |
|---|---:|---:|
| Four entries, at 72, 1023, 1297 and 1298 | 162 | 128 |
| All seven entries and the consequences for states | 666 | 5,994 |

The counts include prerequisites. The proof was checked in stages. For this addition we matched [eight earlier matrix reports](certificates/ordered-rows-axioms.txt), [24 disk and table reports](certificates/tail-pair-axioms.txt) and [seven reports for the state theorems](certificates/tail-states-axioms.txt). The printed dependencies are subsets of the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. A single clean compilation of all 666 modules remains unverified.

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the arguments, proofs, diagram and checks in coordinated sessions. The earlier work supplied the ordered tests, the first three rows and the connection of the tail matrix to its address. The continuing work checked the split disk proof and joined the seven regions.
