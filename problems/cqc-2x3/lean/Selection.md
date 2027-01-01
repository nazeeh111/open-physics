# A purity test for every choice of bases

**Scope of this page.** The [734-row extension](Reach.md) now reaches qubit purity $38401/64000$. The results and reproduction instructions below concern the earlier 599 rows.

[Illustrated proof](../paper/purity.pdf) · [Source and examples](Radial.md) · [Eleven maximal pairs and optimality](Budget.md) · [Endpoint theorem](certificates/CQC/RadialClosedRelease.lean) · [599 rectangle proofs](certificates/CQC/CheckedSelection.lean) · [Successful build](https://github.com/nazeeh111/open-physics/actions/runs/53165079321/job/164634151368) · [Unrestricted computer-assisted proof](../paper/cover.pdf)

The qubit marginal alone can certify a gap. Write $P=\operatorname{Tr}(\rho_A^2)$ and let $I_Q,I_R$ be the classical mutual informations of the two measurement tables, in bits. The [theorem `CQC.Cover.Support.exact_checked_product`](certificates/CQC/RadialClosedRelease.lean) proves

$$
 P \le \frac{11282564733503297}{20000000000000000}
 \quad\Longrightarrow\quad
 I_Q+I_R+10^{-10} I_Q I_R \le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

The threshold is exactly **0.56412823667516485**. For example, qubit eigenvalues $0.321,0.679$ give $P=0.564082$. The conclusion applies to every joint state with that marginal and every allowed pair of bases. It is strict for the original conjecture whenever both readouts convey information. The purity assumption suffices, and the converse fails even for pure product states.

## What the theorem takes as input

* A positive semidefinite complex $6\times6$ matrix of trace one. Zero eigenvalues and empty columns are allowed, with $0\log 0=0$.
* Four unitary bases. The squared overlaps are $1/2$ on Alice's side and $1/3$ on Bob's.
* The stated bound on qubit purity. No numerical test is assumed.

The proof uses the [actual measurement tables and spectral entropies](PhysicalReplay.md). In the larger region described next, `Selected.classified` also characterizes equality. A state with zero gap is a product or has a [classical record in one setting](../README.md#when-does-equality-hold).

## From two probabilities to the purity test

Score the qubit outcomes $+1,-1$. If the first outcome has probability $p$ in one setting and $q$ in the other, order $|2p-1|$ and $|2q-1|$ as $x\le z$. These are absolute projections of the Bloch vector along perpendicular axes. Consequently $x^2+z^2\le 2P-1$.

The proof covers the triangle $0\le x\le z\le1/5$ and [599 closed rectangles](certificates/radial.json) in the ordered sector. For a rectangle with left edge $a$ and lower edge $b$, any point in it with $x\le z$ satisfies

$$
 x^2+z^2 \ge a^2+\max(a,b)^2.
$$

The [smallest such value among omitted rectangles](certificates/CQC/RadialSelection.lean) is $0.1282564733503297$, at address 47. The remaining part of the sector outside the rectangle cover and above the triangle cannot meet the disk $x^2+z^2\le 16/125$. This follows from the [strip proof](certificates/CQC/StripGeometry.lean) up to $z=1999/2000$, and from $z^2>16/125$ above it. This gives the [first purity theorem](certificates/CQC/RadialRelease.lean) at $P\le141/250=0.564$.

### Why the first omitted corner is allowed

The larger open disk $x^2+z^2<0.1282564733503297$ can meet only the 104 rows with strictly smaller ordered lower corners, or the central triangle. The same strip argument applies because this squared radius is less than $0.851$. To include the boundary, approach the point along the ray from the origin. The finite union of the closed rectangles and triangle is closed. This [limit argument](certificates/CQC/RadialOptimal.lean) gives the [exact theorem](certificates/CQC/RadialClosedRelease.lean) using the 104 interior rows. At $P=141/250$, only 103 are used by the analogous geometric test.

At a larger radius the cover omitting row 47 fails. Near its ordered lower corner $(0.24628536,0.25999999)$, a small equal increase in both coordinates gives a point lying in no other rectangle. Lean [checks the corner against all 1,753 boxes](certificates/CQC/RadialSharp.lean). This limit is sharp for the specified geometric cover. The unrestricted inequality remains valid outside it by the computer-assisted proof.

The rectangles alone capture points beyond the disk. The triangle and those rectangles together have [ordered area](certificates/CQC/RadialArea.lean) $0.15180949317424175$, more than three eighths of the sector of area $\pi/8$. This compares planar areas. It assigns no probability to states or to choices of bases.

## Six tests on the outcomes

The same bound holds even outside the purity test if the ordered pair satisfies **both** bounds in any one row below. In this use the guarantee is for the measured pair of settings.

| Smaller mean $x$ at most | Larger mean $z$ at most |
| ---: | ---: |
| 0.22641509 | 0.40 |
| 0.195 | 0.60 |
| 0.16 | 0.68 |
| 0.15 | 0.78 |
| 0.12 | 0.83 |
| 0.09 | 0.88 |

For example, probabilities $0.54$ and $0.93$ give $(x,z)=(0.08,0.86)$. The sum of squares is $0.746$, so $P\ge0.873$. The last row applies. The [proof of the six tests](certificates/CQC/RadialBands.lean) uses closedness to include each upper endpoint. The [combined theorem](certificates/CQC/RadialRelease.lean) then applies the entropy estimate.

## What was checked

| Step | Evidence |
| --- | --- |
| Rows | The [earlier assembly](Hosted.md) has 327 distinct addresses. The [456-row proof](https://github.com/nazeeh111/open-physics/blob/ae1906a96223f8e68daa8237a1b7d96ddf112bee/problems/cqc-2x3/lean/Selection.md) added 129. A further 143 give 115 B, 3 T and [all 481 U rows](certificates/CQC/ClosedRows1272To1753.lean). Each row needs a matrix and a disk proof. |
| Physical result | The [combined build](https://github.com/nazeeh111/open-physics/actions/runs/53162379619) checks all 599 together, the disk inclusion and the all-rank product bound. The final five modules passed a separate replay of 48 declarations, with none excluded. |
| Closed endpoint | The [endpoint build](https://github.com/nazeeh111/open-physics/actions/runs/53165079321) replays those 48 declarations plus 52 more in five additional modules. No declarations were skipped or repeated. The [additional reports](certificates/closed-axioms.txt) cover the closed-radius argument, sizes and limiting obstruction. |
| Independent checks | The five source files regenerated from the integer data agreed with the hosted files. The [28 named dependency reports](certificates/selected-axioms.txt) used only standard Lean foundations. Our independent reconstruction traced 13,622 modules. Their complete source manifest matches the [clean Linux reconstruction](https://github.com/nazeeh111/open-physics/actions/runs/53163543890). These checks compare the sources without recompiling them. |
| Unrestricted formal proof | For this list the [equivalence `CheckedSelection.remaining`](certificates/CQC/CheckedSelection.lean) leaves 1,154 of 1,753 addresses. The [integer verifier](../checks/cover/replay-tables/README.md) passed all 1,753 independently. The full preprint awaits peer review. |

## Reproduction

Run from this directory with Python 3.11 or newer. The first command checks the ledger, selection and source hashes without a compiler. The second checks the geometry, matches all 599 matrix and disk proof references and compares the [reported dependencies](certificates/selected-axioms.txt) with the source. The third command checks the additional sources. The last commands materialize all the proof files in a new directory and invoke Lean 4.19.0. Allow substantial disk, memory and time for the full build.

~~~sh
python3 -IB certificates/radial_project.py --check
python3 -IB certificates/verify_selection.py
python3 -IB certificates/closed_project.py --check
work=$(mktemp -d)
python3 -IB certificates/closed_project.py --prepare "$work/selection"
cd "$work/selection"
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.RadialSharp
~~~

The SHA-256 of the generated file `radial-source.sha256` for this release is `099f3f99be34e2fbcafad9de4ea15543984402ff3e03b5c9968710cd8699250e`. Lean checks the numerical propositions. [The runner revision](https://github.com/nazeeh111/open-physics/commit/6b00a460736d3140fee328eaf1a816e4254a9488) uses previously checked imports. The portable build generates sources for the imports as well. See [the earlier replay guide](CheckedRows.md#reproduction) for the common dependencies.

## Credit

Nazeeh Abdul-Hadi selected the question and directed the research. OpenAI Codex developed the proofs and verification in two coordinated sessions. The [row verification work](https://github.com/nazeeh111/open-physics/commit/6b00a460736d3140fee328eaf1a816e4254a9488) supplied the larger assembly, selection test, area computation and integrated theorem. The companion work supplied the first purity and product arguments, the closed-disk theorem, the exact threshold and the independent source and geometry checks. The [joint endpoint revision](https://github.com/nazeeh111/open-physics/commit/1dcd4b6ccee912103f813e7891138dd353ea1fc8) combines these proofs with the row session’s direct test at corner 47.
