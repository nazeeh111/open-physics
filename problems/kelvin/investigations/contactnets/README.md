# Contact surfaces cannot replace A15

[Read the paper](nets.pdf) or [open the AMS source](nets.tex). This is a proof draft with exact finite checks and a separate geometric argument.

The vertices of the dual triangulation represent dodecahedra or hexagonal barrels. The contact complex consists of all simplices whose vertices are dodecahedra. A single contact means two dodecahedra share a face.

The paper applies to simplicial universal lifts of three-torus triangulations with the two specified links. It also applies to equal-volume, uniformly bounded Euclidean cell decompositions with the topological dual in Section 1. The general graph hypotheses are two-sided cubic growth and a uniform radius bound on contractions of loops in graph balls.

## Results

- **Points, curves and surfaces suffice for rigidity.** If all contact components are manifolds of dimension at most two, including surfaces with boundary, the universal triangulation is A15. There is no bound on how many contacts are allowed.
- **Three-dimensional components require specific boundary degrees.** When all contact components are manifolds, every non-A15 example must have both a boundary vertex of degree eight and one of degree four or seven within bounded distance of every vertex. The degrees count edges in the boundary of a three-dimensional component. The two vertices may lie on different components.
- **Five local configurations cover the general case.** Every vertex in a non-A15 example must be near at least one configuration in Figure 1. Four concern a vertex whose contact link has triangles. The fifth involves two adjacent vertices with contact links consisting of one edge and two disjoint edges respectively. The theorem leaves the existence of assemblies with such configurations unresolved.
- **Antipodal directions give a separate obstruction.** Every sufficiently large ball in a non-A15 example fails a local selection test. Mark some contact edges so that at each interior dodecahedron exactly two are marked and point to opposite vertices of its icosahedral link. The argument gives no practical radius.
- **A compact boundary has positive genus.** In the manifold case, let `v4`, `v7`, `v8` count boundary vertices of the indicated degrees. Let `w` count degree-six vertices incident to three boundary edges each belonging to exactly one contact tetrahedron. Each compact connected boundary satisfies `2 v8 = 2 v4 + 2 v7 + 3 w` and has genus `1 + (v7 + w)/4`.

The argument combines marked vertex links, two successive interior subcomplexes and a choice of antipodal directions. These allow a decomposition into pieces with a vertical flow. Nonnegative curvature of the transverse surfaces bounds the number of fibres carrying contacts. Uniformly frequent contacts then contradict cubic growth. This establishes a conditional combinatorial result. The unrestricted two-link question and the surface area comparison for Kelvin's problem remain open here.

## Replay

From this directory run the following command in assertion-enabled Python 3.11 or later. Only the standard library is needed.

```sh
python3 -B check.py
```

The [recorded verification](verification.txt) uses the project sources [contacts.py](../adjacency/contacts.py), [links.py](../../proofs/links.py), [assembly.py](../../proofs/assembly.py) and [walks.json](../../proofs/walks.json). All graph filters are recomputed. No saved list of accepted transitions or proprietary solver is required. The paper uses [the barrel and contact results](../adjacency/README.md) and [the mixed-link argument](../../proofs/assembly.md) for the prior isolated case.

| Program | Exact checks |
|---|---|
| [reduce.py](reduce.py) | Exceptional links, flag transitions, closure of the three-chart family, contact sheets and the apex alternative |
| [boundary.py](boundary.py) | All allowed boundary degrees and the edge signs giving the genus identity |
| [finite.py](finite.py) | The finite subsystem's flag presentation, elimination and word rewriting |
| [solid.py](solid.py) | Boundary directions and local possibilities after removing boundary vertices twice |
| [spines.py](spines.py) | Antipodal markings, five surviving link patterns and the transverse metric identities |
| [apex.py](apex.py) | All projected flag crossings, 188 affine coordinate frames and winding at ordinary edges |

For the paper run pdfLaTeX twice on `nets.tex`. The diagram and bibliography are embedded. The computations verify the discrete tests described in the paper. The limiting, topological and geometric arguments require mathematical review.
