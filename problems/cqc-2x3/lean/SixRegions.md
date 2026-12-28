# What six rectangles prove

[Full preprint](../paper/cover.pdf) · [The theorem in bits](certificates/CQC/SixRows.lean) · [Run the proof](#reproducing-the-results) · [The outstanding finite check](Table.md)

Give the qubit outcomes scores $+1$ and $-1$. If the first outcome has probability $p$, the absolute mean is $|2p-1|$. Compute it separately for the two settings. Call the smaller result $x$ and the larger one $z$.

For example, qubit probabilities $0.53$ and $0.69$ give $x=0.06$ and $z=0.38$. These coordinates belong to row 1298. The theorem covers **every** state with these means and every allowed choice of bases. There is no restriction on the qutrit outcome probabilities or the rank of the state.

![Five closed rectangles near a fair qubit readout and a sixth near x equal to 0.265 and z equal to 0.28. The panels use different scales.](six-regions.svg)

The numbers label rows of the two archived tables, starting at zero. Each shaded rectangle includes its edges. The panels use different scales. White space lies outside this particular six-row result. The [other proved regions](Cover.md) cover some of that space.

| Address | Name | Smaller absolute mean $x$ | Larger absolute mean $z$ |
|---:|---|---|---|
| 1272 | U01_0001 | $[0,0.01]$ | $[0.36875,0.375]$ |
| 1282 | U01_0011 | $[0,0.04]$ | $[0.375,0.40]$ |
| 1273 | U01_0002 | $[0,0.02]$ | $[0.25,0.2625]$ |
| 1297 | U01_0026 | $[0.04,0.08]$ | $[0.35,0.375]$ |
| 1298 | U01_0027 | $[0.04,0.08]$ | $[0.375,0.40]$ |
| 72 | B01_0073 | $[0.26218159,0.26615565]$ | $[0.27666666,0.28333333]$ |

Every decimal endpoint is exact. As a boundary check, $(0.04,0.375)$ belongs to three rectangles. At $z=0.37$ there is a gap between $x=0.01$ and $x=0.04$.

## What the information bound says

Let $I$ be quantum mutual information and $G$ be $I$ minus the sum of the two classical measurement mutual informations, all in bits. Write $a^2$ and $b^2$ for the variances of the qubit scores after taking their conditional means given the paired qutrit outcomes, in the order $x,z$. An empty column contributes zero. On the union of the six rectangles [`on_six`](certificates/CQC/SixRows.lean) proves

$$
(\ln 2)G\;\ge\;\frac{z^2a^2+x^2b^2}{400\,000\,000}.
$$

The equality cases for $G=0$ are products and the [perfectly recoverable records](../README.md#when-does-equality-hold). In the three new rectangles the smaller mean is bounded away from zero. The following two consequences show that **only products give equality** there.

| Where | Certified lower bound on $G$ |
|---|---|
| [Row 72](certificates/CQC/BoundedGap.lean) | $I/6\,400\,000\,000$ |
| [Rows 1297 and 1298 together](certificates/CQC/AdjacentGap.lean) | $21 I / 6\,250\,000\,000\,021$ |

Here is how the constants arise. If $x\ge l\ge0$ and $z\le u\le1$, set $c=l^2(1-u^2)/400\,000\,000$. The [relative bound](certificates/CQC/UniformInformation.lean) gives $G\ge c I/(1+c)$, including at $I=0$. Row 72 uses its exact endpoints and rounds the coefficient down. For the adjoining rows use $l=1/25$ and $u=2/5$. Positivity of the coefficient excludes equality at every correlated state.

## What the kernel checks

The calculation uses two tables in the same order. One selects the matrices and all eighteen pivot orders for each of these three new entries. The other selects two strings describing subdivisions of a disk. Each computation has to refer to the original row, including its index and precision flags.

1. The [matrix generator](certificates/split_word.py) separates the lower- and higher-order matrices. For example, row 72 has orders [five](certificates/CQC/BlocksB01At0073Low.lean) and [nine](certificates/CQC/BlocksB01At0073High.lean). The [combination](certificates/CQC/BlocksB01At0073.lean) takes both proofs and checks the remaining hypotheses. The [address proof](certificates/CQC/AddressB01At0073.lean) identifies the packed input.
2. The [disk generator](certificates/ordered_disks.py) recovers the literal subdivisions from the archives. Lean parses and checks the original data in both directions. The two calculations meet at [72](certificates/CQC/TwinB01_0073.lean), [1297](certificates/CQC/TwinU01_0026.lean) and [1298](certificates/CQC/TwinU01_0027.lean).
3. The [four-row proof](certificates/CQC/FourRows.lean) combines 72 with the [three earlier entries](certificates/CQC/ThreeRows.lean). The [six-row proof](certificates/CQC/SixRows.lean) adds the two adjoining rows. The later [seven-row proof](SevenRegions.md) includes one more rectangle with a large qubit mean. The [unrestricted theorem](certificates/CQC/GlobalRelease.lean) still requires checks at the other 1,746 addresses.

## Reproducing the results

Use the [pinned project and build commands](PhysicalReplay.md#reproduction) with Lean 4.19.0. Start in this directory. Use a fresh path for each command. The two runs below are alternatives. The second includes all the physical deductions.

~~~sh
out=$(mktemp -d)
lake env python3 -IB certificates/six_replay.py "$out/selected"
lake env python3 -IB certificates/six_replay.py "$out/physical" --states
python3 -IB certificates/six_map.py "$out/physical"
~~~

The default run checks the three new pairs of inputs. The option `--states` also regenerates the earlier three rows and all 77 comparisons. If a [checked catalogue](PhysicalReplay.md#reproduction) is available, add `--catalogue PATH` to the physical run. This reuses source files only. The figure checker reads all 24 endpoints back from the SVG and compares them with the original rational inputs.

| Driver | Scope | Modules | Declaration reports |
|---|---|---:|---:|
| [bounded_replay.py](certificates/bounded_replay.py) | [New pair of tests at 72](certificates/bounded-pair-axioms.txt) | 121 | 54 |
| Same, with `--states` | [Four rectangles](certificates/bounded-states-axioms.txt) | 618 | 5,902 |
| [six_replay.py](certificates/six_replay.py) | [Three new pairs of tests](certificates/adjacent-pair-axioms.txt) | 142 | 96 |
| Same, with `--states` | [Six rectangles](certificates/adjacent-states-axioms.txt) | 643 | 5,955 |

These counts include the shared imports prepared by the drivers. Each linked report lists the corresponding additions. The scripts accept `--generate-only` to reconstruct inputs without compiling. The release was checked in stages with existing compiled dependencies. We regenerated the sources and matched the 77 additional declaration reports. A single clean compilation of all 643 modules remains unverified. The independent integer replays of the whole table are documented [separately](Table.md).

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the mathematical arguments, programs, diagrams and Lean proofs in coordinated sessions. The earlier session supplied the global implication and the first three rows. The continuing session added the bounded row, the adjoining strip and the combined theorem.
