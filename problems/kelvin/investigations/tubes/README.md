# Two local tests without a length bound

[Ten-page proof](tubes.pdf) · [AMS source](tubes.tex) · [Graded reference partition](../refinement/README.md)

**Arbitrarily long junctions are allowed.** One test allows any topology. The other controls only the boundaries of labelled films and allows their interiors to move freely. Both rule out mean full surface area at or below 5.28833 in specific neighbourhoods of the graded partition. The unrestricted Kelvin value remains open.

## Arbitrary topology

Assign the pieces of a candidate partition to reference chambers, with total assigned volume at most one per chamber. Each piece can instead be left unassigned. A point is exceptional if it is unassigned or farther from its assigned chamber than the distance in the first column. Use the upper limiting fraction of exceptional volume in growing cubes or balls.

| Allowed distance | Maximum exceptional fraction | Certified lower bound on mean full area |
| --- | --- | --- |
| 0.00001 | 0 | 5.288332123409 |
| 0 | 10⁻¹¹ | 5.288331333465 |
| 0.00001 | 5 × 10⁻¹³ | 5.288330455333 |

These are separate sufficient conditions. Chambers may split, change neighbours and have arbitrarily remote pieces. For unit volumes, Corollary 2 also gives a test without a proposed assignment. Average the volume of the symmetric difference between the old and new chambers containing the same observation point. An upper limiting average at most 10⁻¹¹ suffices.

The proof attaches a vector field to every label. Any two fields differ by at most one, so their flux across **any** new wall is bounded by its area. Blending the fields in the reference edge and vertex regions costs a controlled amount even if the new partition has many walls there. No tracing of its junctions is needed.

## Unrestricted film interiors

A separate comparison gives **at least 5.288330414355**. It retains the labelled oriented films of a genuine unit-volume partition. Each new film boundary minus the old one must bound a surface in the closed 10⁻⁹-neighbourhood of the old triple curves. The surface can have arbitrarily large area with multiplicity. For example, endpoint-compatible Lipschitz matching within 10⁻⁹ works at any length. This comparison covers arbitrary period multiples and uniformly localized aperiodic labelled partitions.

A single Lipschitz map collapses the tube to the old graph. The proof tracks signed chamber volumes after the map, since the images may overlap. This gives a different trade-off from the [earlier moving-curve result](../refinement/refinement.pdf), which allowed displacement 10⁻⁴ with a length cap.

## Replay

Use Python 3.11 or later from the Kelvin project root with assertions enabled. The checks need only the standard library. Reproduce the reference area, polynomial flux and triple-edge imbalance using the [companion commands](../refinement/README.md#arithmetic-replay). Then run

```sh
python3 -B investigations/tubes/labels.py
python3 -B investigations/tubes/collapse.py
```

The [label calculation](labels.txt) reintegrates the exact volumes and bounds the derivatives and strip areas in the rational charts. The [graph calculation](collapse.txt) checks all 552 polynomial arcs, the 506 vertices including subdivision knots and the separation of nonincident arcs in the lift. The paper explains how these finite inequalities imply the two comparisons. Compile the source twice with pdfLaTeX.
