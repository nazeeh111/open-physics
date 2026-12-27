# Discrete tests on the recorded rectangles

[Coverage](Cover.md) · [Geometric itinerary](RecordedProof.md) · [Replay](certificates/rectangle_replay.py)

## Verified statements

The [record reader](certificates/read_tiles.py) compares the generated data with the paper's integer inputs. The [itinerary proof](certificates/CQC/RecordedProved.lean) accounts for all 5,421 visits to 1,753 distinct rectangles in 250 slabs. The subsequent Lean checks attach a proposition to each *entry*, so membership in an itinerary list carries the actual data for that visit. Reuse of a geometric rectangle with a different coefficient array would require a proof for that array.

**Affine trials.** Lean proves `all_corners` on the concrete itinerary. Both signed matrices are checked for each of 10,980 vertex trials, giving 21,960 five-dimensional matrix tests and 26,928 scalar sign tests. The [corner theorem](Corner.md) gives the moment inequalities for the two bounded trials, the single tail trial and the reverse unrestricted trial throughout each closed rectangle. The forward unrestricted trial depends on a non-affine atom entry and needs a separate argument.

The [application](certificates/CQC/AffineProved.lean) uses this result to remove the corner checks from the hypotheses. Its remaining premise is [defined explicitly](CQC/CornerResidual.lean) and includes the other moment, cost, matrix and disk conditions. The [report](certificates/rectangle-affine-axioms.txt) lists the axiom dependencies of the assembled theorems. The generated finite tests use `decide +kernel`. Digests establish reproducibility and play no role in the proofs.

## Reproduction

Use the pinned Lean project. Run from its root, with a new output directory on a filesystem that supports symlinks. The [record manifest](certificates/tile-source.sha256) and [affine manifest](certificates/affine-source.sha256) specify the expected files in compilation order.

```sh
lake build CQC.TileLeaves CQC.CornerResidual
tmp=$(mktemp -d)
lake env python3 -IB certificates/rectangle_replay.py "$tmp/checked"
```

The affine stage compiles 56 modules including the record stage. It reads the archived inputs, generates the Lean definitions, checks source digests, compiles the files, and matches the names and dependency lists printed by Lean. The log for each module and the aggregate `reports.txt` are retained in the chosen directory. To inspect the generated files without running Lean, use `--generate-only` with a separate directory. This option performs no proof checking.
