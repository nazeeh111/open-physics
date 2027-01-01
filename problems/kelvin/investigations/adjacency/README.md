# Barrel assemblies and dodecahedral contacts

These results concern triangulations with the two specified Frank–Kasper vertex links. The dual cells are dodecahedra and hexagonal barrels. A contact here means a dodecahedron sharing a face with another dodecahedron.

## Main results

- [A local test for A15](contacts.pdf) allows arbitrary contacts. If a barrel has three dodecahedral neighbours, each isolated from the other dodecahedral positions **within that barrel link**, the universal triangulation is A15. In any other finite assembly with one quarter dodecahedra, at least half of those dodecahedra touch another one. At least 21 contacts occur per 166 cells, counting each shared face once. The proof also covers limiting densities. [Source](contacts.tex)
- [Hexagonal barrels force supercubic growth](barrels.pdf) classifies assemblies made entirely of barrels. Their simply connected lifts are stacks of triangular sheets. In the simply connected lift, every edge ball of radius `6r` contains at least `r⁴` vertices. No three-torus admits such a triangulation. The eight-cell example of Jeong is recovered as a torus bundle whose monodromy matrix has rows (1,1) and (1,2). [Source](barrels.tex)
- Together with the [mixed-link proof](../../proofs/assembly.md), this removes its requirement that at least one dodecahedron occur. In a three-torus or a simply connected lift of at most cubic growth, isolation of all dodecahedra suffices. For a Euclidean tiling with unit volumes, uniformly bounded diameters and the topological dual specified in Section 4 of the contact paper, every non-A15 assembly must have contacts within a fixed graph distance of every vertex. The explicit distance is very large.

A simplicial universal lift is essential. A small quotient may identify neighbours if this condition holds. All statements concern combinatorics or topology. The existence of a bounded Euclidean non-A15 assembly with frequent contacts remains open here. These results give no area comparison for unrestricted Kelvin competitors.

## Exact replay

From this directory with Python 3.11 or later, using only the standard library, run

```sh
python3 -B check.py
```

The [recorded run](verification.txt) also compares every entry of Jeong’s example directly to the pinned source. Without the two optional files the verifier compares the generated arrays to their recorded digests. For the entry-by-entry version, use [Challenge.lean](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/formalization_a15/Challenge.lean) and [A15Bridge.lean](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/formalization_a15/KelvinA15/A15Bridge.lean) at revision `6cf9bf96f940d0af0a2868072ed8fb23b8de515f`.

```sh
python3 -B check.py /path/to/Challenge.lean /path/to/A15Bridge.lean
```

Each program also runs on its own.

| Program | What it checks |
|---|---|
| [barrels.py](barrels.py) | All matchings of a pure barrel link, all compatible edge and triangle frames, transport of layer directions and integer displacements |
| [model.py](model.py) | Independent construction of actual tetrahedra in the eight relevant three-bit windows of the layer model |
| [jeong.py](jeong.py) | Reconstruction of all 576 dart gluings and the three 72-entry local arrays of [Jeong, Theorem 3.4](https://hexagonmath.org/2612.00384v1) |
| [standard.py](standard.py) | Empty spheres, exact volume and vertex links of the A15 reference, using graph routines from contacts.py |
| [contacts.py](contacts.py) | All 8,519 partial matchings, propagation of flag constraints, the A15 component and [integer charges](charges.txt) on every other permitted transition |
| [patch.py](patch.py) | Local radius bounds and lengths of the mixed-system walks, importing [links.py](../../proofs/links.py), [assembly.py](../../proofs/assembly.py) and [walks.json](../../proofs/walks.json) |

The integer charges were discovered by linear programming on directed slot orbits. Their correctness is checked directly by addition and comparison. The verifier needs no optimizer. The scripts establish the finite statements. The papers supply the arguments passing to arbitrary triangulations and periods.

For the two papers run pdfLaTeX twice on each source. Both use the AMS article class. All figures and references are embedded.
