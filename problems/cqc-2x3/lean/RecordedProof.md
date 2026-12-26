# The concrete rectangle itinerary

[General reduction](Records.md) · [Replay](certificates/record_replay.py) · [Conclusion](certificates/CQC/RecordedProved.lean) · [Dependency report](certificates/record-axioms.txt)

All 1,753 rectangle records were checked in Lean 4.19.0. This includes the four geometric bounds and the cone checks for the corner weights. There are 26 files of records. A further file proves, by equality of the 21 groups of lists, that projecting the data to their rectangles gives exactly the [previously checked geometric cover](CQC/CoverData.lean). These are equalities in Lean, without an external assertion about the correspondence of the arrays. Repeated visits to an entry use the same Lean definition.

The conclusion `of_recorded` is an implication. Its hypothesis `Remaining` requires the [pointwise tests](CQC/TileExact.lean) on each entry of the itinerary. Membership in the geometric cover alone gives no such inequality. The [affine moment reduction](Corner.md) describes a separate way of proving part of that hypothesis.

## Replay from the published files

Run from the Lean directory, with the project's pinned dependencies. The output directory must be new. The replay places all generated sources, objects and diagnostics there.

```sh
lake build CQC.TileLeaves
tmp=$(mktemp -d)
lake env python3 -IB certificates/record_replay.py "$tmp/records"
```

The script checks the [manifest](certificates/tile-source.sha256) and runs an independent decoder on the generated arrays. It uses the checked-in `TileIndex` after a byte comparison. It then checks the 26 record modules, the itinerary and the conclusion with warnings treated as errors. Each generated proof uses the Lean kernel. The final report must match exactly. With `--generate-only` the script stops before Lean execution.
