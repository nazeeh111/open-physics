# Discrete tests on the recorded rectangles

[Coverage](Cover.md) · [Geometric itinerary](RecordedProof.md) · [Replay](certificates/rectangle_replay.py)

## Verified statements

The [record reader](certificates/read_tiles.py) compares the generated data with the paper's integer inputs. The [itinerary proof](certificates/CQC/RecordedProved.lean) accounts for all 5,421 visits to 1,753 distinct rectangles in 250 slabs. The subsequent Lean checks attach a proposition to each *entry*, so membership in an itinerary list carries the actual data for that visit. Reuse of a geometric rectangle with a different coefficient array would require a proof for that array.

**Affine trials.** Lean proves `all_corners` on the concrete itinerary. Both signed matrices are checked for each of 10,980 vertex trials, giving 21,960 five-dimensional matrix tests and 26,928 scalar sign tests. The [corner theorem](Corner.md) gives the moment inequalities for the two bounded trials, the single tail trial and the reverse unrestricted trial throughout each closed rectangle. The forward unrestricted trial depends on a non-affine atom entry and needs a separate argument.

The [application](certificates/CQC/AffineProved.lean) uses this result to remove the corner checks from the hypotheses. Its remaining premise is [defined explicitly](CQC/CornerResidual.lean) and includes the other moment, cost, matrix and disk conditions. The [report](certificates/rectangle-affine-axioms.txt) lists the axiom dependencies of the assembled theorems. The generated finite tests use `decide +kernel`. Digests establish reproducibility and play no role in the proofs.

**Nonlinear moments.** Lean proves the six control inequalities for each of the two edges and each sign of the [forward unrestricted trial](Fifth.md). There are 481 rectangles, so this adds $481 \cdot 2 \cdot 6 \cdot 2 = 11{,}544$ five-dimensional tests. Together with the affine checks it accounts for all 33,504 signed moment matrices. [MomentsProved](certificates/CQC/MomentsProved.lean) supplies the moment premise on every visit. The [remaining predicate](CQC/FifthRest.lean) still requires the cost, matrix and disk inequalities. See the [source manifest](certificates/fifth-source.sha256) and [cumulative axiom report](certificates/rectangle-fifth-axioms.txt).

**Auxiliary costs.** The [cost checks](Costs.md) give the unrestricted ceiling and the bound on the tail weight. The unrestricted group has 21 integer controls on each of 481 rectangles. The tail group has 280 rectangles. [CostsProved](certificates/CQC/CostsProved.lean) deduces the tile conditions from just the matrix-form and disk inequalities, using the previous moment results. See the [source manifest](certificates/cost-source.sha256) and [cumulative axiom report](certificates/rectangle-cost-axioms.txt).

**Deletion and pivot conditions.** For every unrestricted entry the auxiliary pivot lies strictly between zero and the trial height. For each tail entry the omitted atom coordinates vanish. These facts justify the [matrix compression](MatrixReduction.md) on the recorded data. [FrameProved](certificates/CQC/FrameProved.lean) proves that the two compressed matrix tests and the disk support estimates suffice. The remaining predicates are called `MatrixTests` and `DiskTests`. See the [source manifest](certificates/frame-source.sha256) and [cumulative axiom report](certificates/rectangle-frame-axioms.txt).

## Reproduction

Use the pinned Lean project. Run from its root, with a new output directory on a filesystem that supports symlinks. The [record manifest](certificates/tile-source.sha256), [affine manifest](certificates/affine-source.sha256) and the three further manifests linked above specify the expected files in compilation order.

```sh
lake build CQC.TileLeaves CQC.CornerResidual CQC.FifthRest CQC.LastTests CQC.MatrixEntry
tmp=$(mktemp -d)
lake env python3 -IB certificates/rectangle_replay.py "$tmp/checked"
```

The final stage compiles 103 modules including the record stage. It reads the archived inputs, generates the Lean definitions, checks source digests, compiles the files, and matches the names and dependency lists printed by Lean. The log for each module and the aggregate `reports.txt` are retained in the chosen directory. To inspect the generated files without running Lean, use `--generate-only` with a separate directory. This option performs no proof checking. To stop after an earlier proof, use `--through affine`, `--through fifth` or `--through cost`.
