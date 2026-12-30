# A closed region and a rank-two example

[Verification note (PDF)](../paper/verification.pdf) · [Source and rational check](../paper/arxiv/verification.tar.gz) · [Unrestricted preprint](../paper/cover.pdf) · [Formal proof](certificates/CQC/VerifiedStrip.lean)

**Two complementary measurements together reveal at most the quantum mutual information.** The preprint gives a computer-assisted proof on the full state space. The Lean proof is partial. The regional result and both examples below have no assumption about the remaining table entries.

The counts below refer to `VerifiedStrip` alone. The [combined proof](Combined.md) now includes 21 distinct addresses, with 1,732 remaining.

## A whole region from two probabilities

For Alice's two bases, let $p$ and $q$ be the probabilities of her first outcome. Set

$$
x=\min(|2p-1|,|2q-1|),\qquad z=\max(|2p-1|,|2q-1|).
$$

The theorem [`CQC.Cover.Support.closed_band`](certificates/CQC/VerifiedStrip.lean) proves the inequality on the closed rectangle

$$
0\le x\le \frac{1}{25},\qquad \frac{21}{80}\le z\le \frac{3}{10}.
$$

It covers every rank, arbitrary complex basis matrices with squared overlaps $1/2$ and $1/3$, and any qutrit marginal. In particular, the bounds describe intervals of **physical means**, with both endpoints included. The proof accepts positive semidefiniteness and trace one directly. It sums only over [positive eigenvalues and positive cells](CQC/ExplicitBits.lean).

For a short statement using the symbols of the experiment, read [`MeasurementStatement.region`](certificates/CQC/MeasurementStatement.lean). This separate file writes out the Born probabilities, the two partial traces and both entropy sums before it applies the regional theorem. It takes only the state, the bases, the overlap conditions and the two bounds on the means as input.

Let $G$ denote the quantum mutual information $I_{AB}$ minus the sum of the two measured mutual informations, in bits. For the readout of smaller absolute mean, let $a^2$ be the variance of Alice's conditional mean given Bob's outcome, and let $b^2$ be the analogous variance for the other readout. Assign Alice's two outcomes the values $+1$ and $-1$. The theorems `Strip.classified` and `Strip.relative` give

$$
 (\ln 2)G\ge k(z^2 a^2+x^2 b^2),\qquad
 G\ge\frac{r}{1+r} I_{AB},\qquad
 k=\frac1{400\,000\,000},\quad r=kx^2(1-z^2).
$$

For $x>0$, `Strip.equality` shows that only products attain equality. At $x=0$, a measurement can recover a [classical record](../README.md#when-does-equality-hold) and the other can be independent. The [closed join rules](certificates/CQC/ClosedSubcover.lean) retain the whole shared edge and the successful address. Each leaf reads the four coordinates at that address directly from the Lean archive.

## Two basis pairs, one state

Two parties hold the same label with probabilities $2/3$ and $1/3$. The corresponding orthogonal signal states give a rank-two density matrix with four zero eigenvalues. Change only Alice's two bases and keep Bob's bases fixed.

| First qubit measurement | Gap in bits | Lean statement |
|---|---:|---|
| Squared overlap $400/401$ with the matching signal | $G>23/1203$ | [`example_strict`](certificates/CQC/TiltedBases.lean) |
| Signal basis | $G=0$ | [`aligned_equality`](certificates/CQC/AlignedRecord.lean) |

In the tilted case the first table is $\left(\begin{smallmatrix}800&1&0\\2&400&0\end{smallmatrix}\right)/1203$. Bob reads the label perfectly. The other setting gives zero information. The remaining uncertainty about the label is therefore

$$
G=\frac{801}{1203} h(1/801)+\frac{402}{1203} h(1/201),
$$

where $h$ is binary entropy. The [entropy proof](certificates/CQC/TiltedRecord.lean) uses $801>2^9$ and $201>2^7$. It handles the empty column exactly. The [independent rational check](certificates/verification_example.py) encloses the gap strictly between $0.024328974633114$ and $0.024328974633115$ bits.

In the note the signal vectors are tilted relative to the coordinate basis. In Lean they *are* the coordinate basis. Expressing both measurements in those coordinates gives the real matrix `turn` and its product with the Hadamard matrix. This is the same experiment. The two examples have separate direct proofs regardless of how far the archive calculation has progressed.

## What this calculation checks

The two arithmetic proofs for each address test a matrix calculation and a scalar inequality on a disk. They must use the same stored input. The counts below describe the proof in [VerifiedStrip.lean](certificates/CQC/VerifiedStrip.lean), including the [seven earlier rows](SevenRegions.md). The [project proof map](Cover.md) tracks later combinations with other verified entries.

| Arithmetic test | Addresses proved | Addresses still required |
|---|---:|---:|
| Matrix | 12 | 1,741 |
| Disk | 18 | 1,735 |
| Both | 12 | 1,741 |

**Both tests hold at addresses 72, 1023, 1272–1277, 1282, 1288, 1297–1298.** The disk test alone is proved at 1278–1281, 1289–1290.

`Progress.counts` gives the three residual cardinalities. `Progress.sides` proves that checking the two specified remaining sets is equivalent to `Concrete.passed = true`. `Support.completed_address` applies the bound on any completed rectangle. `Support.from_unfinished_tests` gives the statement in bits with exactly the two outstanding finite hypotheses. A missing row is a remaining requirement of this proof method. It does not imply a violating state.

The [independent integer programs](Table.md) passed the full calculation, including 100,944 matrix controls and 3,226 disk directions on 516,698 cells. The Lean proofs already include the [77 fixed comparisons](FixedComparisons.md), the geometric union, the discrete checks and the analytic implication. No external numerical result is imported as a theorem.

## Reproduction

Use the [ordinary Lean 4.19.0 build](README.md#reproduction) with the checked-in mathlib manifest, Python 3.11 or later and a POSIX filesystem. Run the following from this directory. Each new build requires a fresh output path.

~~~sh
out=$(mktemp -d)
python3 -IB certificates/verification_example.py
lake env python3 -IB certificates/tilted_replay.py "$out/example" --recheck
lake env python3 -IB certificates/test_segments.py "$out/tests"
python3 -IB certificates/band_release.py "$out/source" --compare
~~~

The command with `tilted_replay.py` recompiles three example modules, checks all [26 named declarations](certificates/tilted-axioms.txt) and replays their safe declarations in a fresh kernel environment with the ordinary imports. The test script checks the plan, injects missing and mismatched inputs, and compiles a small numerical fixture. The last command reconstructs the table sources for the [chosen addresses](certificates/band.json) and compares them with the published files and [dependency reports](certificates/band-axioms.txt). It does not compile the band.

For the complete build of this **regional result** run

~~~sh
lake env python3 -IB certificates/band_release.py "$out/region"
lake env sh -c 'LEAN_PATH="$1/lib:$LEAN_PATH" lean -j1 -s131072 -DwarningAsError=true \
    --root=certificates certificates/CQC/MeasurementStatement.lean' sh "$out/region"
~~~

The second command applies the regional proof at the independently written type. Its output should match [four declaration reports](certificates/measurement-statement-axioms.txt).

If the first command is interrupted, repeat that command with `--resume` and the same local directory. Resume verifies the compiler identity, the source bytes, imported objects, compiled modules and exact report names before reuse. This assumes a trusted local build directory. For independent verification start in an empty directory. A previously generated catalogue of the 209 checked sources can be supplied with `--catalogue` on the initial call. Ordinary dependencies and the initial [seven-row build](SevenRegions.md#reproduction) are substantial.

The [interval driver](certificates/segment_replay.py) can also prepare an independent proof attempt for any half-open interval of addresses. To inspect the full target without starting the large kernel computation, run

~~~sh
lake env python3 -IB certificates/segment_replay.py "$out/full" 0 1753 --generate-only
~~~

To start that computation use the same directory and replace `--generate-only` with `--resume`. The generic full plan reuses the seven earlier rows. It generates 3,492 individual decisions for the other 1,746 addresses, including those added in this release, and joins 110 blocks. Only the full interval emits the final application to arbitrary states. This plan was generated and audited. It has not been compiled in full.

## Scope of the replay

The band proof adds 18 Lean files with 43 named dependency reports to the earlier 666-module build. Including its prerequisites, the regional plan therefore has 684 modules and 6,037 reports. We checked the proof in stages with Lean 4.19.0, warnings treated as errors and pinned earlier imports. The named results use only subsets of propositional extensionality, classical choice and quotient soundness. We did not rebuild the entire earlier library and the new files together in one clean run.

The separate measurement statement adds one module and four reports outside the regional plan. An independent kernel replay of [the join rules](certificates/CQC/ClosedSubcover.lean), [the assembled result](certificates/CQC/VerifiedStrip.lean) and [the measurement statement](certificates/CQC/MeasurementStatement.lean) rechecked 10, 51 and 17 declarations respectively. The replay used the 20 external imports, including the numerical decisions from the first compilation. It excluded 60 internal declarations marked unsafe or partial. We also reconstructed the covered set directly from the imports, the archived coordinates and the reports, and checked the object digests. Changing either a row number or a record name failed this check.

The three example files were compiled again from a separate GitHub checkout with the existing ordinary library. Their 26 reports matched byte for byte. A second check replayed 90 declarations from those modules into a fresh Lean environment with just their external dependencies. The replay tool skipped 32 internal declarations marked unsafe or partial. The theorem statements and their printed axiom sets are the primary coverage record.

For the full plan we regenerated the 209 fixed-comparison sources and checked their published digests. We matched all 1,753 entries to their labels, the four bounds of every box and the subdivision counts. The plan test rejects omitted decisions, wrong addresses and a cover with a hole hidden by an overlap of equal area. We also checked a shared edge directly and rejected a join whose endpoint was changed by one unit of the integer grid.

Nazeeh Abdul-Hadi directed this work. OpenAI Codex developed the arguments, calculations, Lean proofs, examples and exposition in coordinated sessions. The seven earlier rows, the qutrit comparisons and the all-rank reductions are credited in the [earlier release](SevenRegions.md) and the [project history](../PRIOR.md). No external peer review is claimed.
