# A purity test for every choice of bases

[Lean theorem](certificates/CQC/RadialRelease.lean) · [456 rectangle proofs](certificates/CQC/CheckedSelection.lean) · [Successful build](https://github.com/nazeeh111/open-physics/actions/runs/53137556746/job/164547755200) · [Unrestricted computer-assisted proof](../paper/cover.pdf)

The qubit marginal alone can certify a gap. Write $P=\operatorname{Tr}(\rho_A^2)$ and let $I_Q,I_R$ be the classical mutual informations of the two measurement tables, in bits. The [theorem `CQC.Cover.Support.checked_product`](certificates/CQC/RadialRelease.lean) proves

$$
 P \le \frac{9}{16}
 \quad\Longrightarrow\quad
 I_Q+I_R+10^{-10} I_Q I_R \le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

For example, qubit eigenvalues $0.33,0.67$ give $P=0.5578$. The conclusion applies to every joint state with that marginal and every allowed pair of bases. It is strict for the original conjecture whenever both readouts convey information. The purity assumption suffices, and the converse fails even for pure product states.

## What the theorem takes as input

* A positive semidefinite complex $6\times6$ matrix of trace one. Zero eigenvalues and empty columns are allowed, with $0\log 0=0$.
* Four unitary bases. The squared overlaps are $1/2$ on Alice's side and $1/3$ on Bob's.
* The stated bound on qubit purity. No numerical test is assumed.

The proof uses the [actual measurement tables and spectral entropies](PhysicalReplay.md). In the larger region described next, `Selected.classified` also characterizes equality. A state with zero gap is a product or has a [classical record in one setting](../README.md#when-does-equality-hold).

## From two probabilities to the purity test

Score the qubit outcomes $+1,-1$. If the first outcome has probability $p$ in one setting and $q$ in the other, order $|2p-1|$ and $|2q-1|$ as $x\le z$. These are absolute projections of the Bloch vector along perpendicular axes. Consequently $x^2+z^2\le 2P-1$.

The proof covers the triangle $0\le x\le z\le1/5$ and [456 closed rectangles](certificates/radial.json) in the ordered sector. For a rectangle with left edge $a$ and lower edge $b$, any point in it with $x\le z$ satisfies

$$
 x^2+z^2 \ge a^2+\max(a,b)^2.
$$

The [smallest such value among omitted rectangles](certificates/CQC/RadialSelection.lean) is $0.1252595545974728$, at address 50. The remaining part of the sector outside the rectangle cover and above the triangle cannot meet the disk $x^2+z^2\le 1/8$. This follows from the [strip proof](certificates/CQC/StripGeometry.lean) up to $z=1999/2000$, and from $z^2>1/8$ above it. The disk therefore lies in the verified union. The inequality $2P-1\le1/8$ gives the result, including the boundary.

The rectangles alone capture points beyond the disk. The triangle and those rectangles together have [ordered area](certificates/CQC/RadialArea.lean) $0.1378232784807248$, over 35% of the sector of area $\pi/8$. This compares planar areas. It assigns no probability to states or to choices of bases.

## What was checked

| Step | Evidence |
| --- | --- |
| Rows | The [earlier assembly](Hosted.md) has 327 distinct addresses. The larger one adds 129 and comprises 12 B, 3 T and 441 U rows. Each row needs a matrix and a disk proof. |
| Physical result | The [combined build](https://github.com/nazeeh111/open-physics/actions/runs/53137556746) checks all 456 together, the disk inclusion and the all-rank product bound. The final four modules passed a separate replay of 42 declarations, with none excluded. |
| Independent checks | The four source files regenerated from the integer data agreed with the hosted files. The 23 named dependency reports used only standard Lean foundations. A separate source check traced 7,788 modules in the dependency graph. It did not recompile those modules. |
| Unrestricted formal proof | For this list the [equivalence `CheckedSelection.remaining`](certificates/CQC/CheckedSelection.lean) leaves 1,297 of 1,753 addresses. The [integer verifier](../checks/cover/replay-tables/README.md) passed all 1,753 independently. The full preprint awaits peer review. |

## Reproduction

Run from this directory with Python 3.11 or newer. The first command checks the ledger, selection and source hashes without a compiler. The other commands materialize the full sources in a new directory and invoke Lean 4.19.0. Allow substantial disk, memory and time for the full build.

~~~sh
python3 -IB certificates/radial_project.py --check
work=$(mktemp -d)
python3 -IB certificates/radial_project.py --prepare "$work/selection"
cd "$work/selection"
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.RadialRelease
~~~

The proof scripts generate source, with every numerical proposition proved in Lean. [The runner revision](https://github.com/nazeeh111/open-physics/commit/12da75eb1704b1222c494feafbda83646c805115) uses previously checked imports. The portable build generates sources for the imports as well. See [the earlier replay guide](CheckedRows.md#reproduction) for the common dependencies.

## Credit

Nazeeh Abdul-Hadi selected the question and directed the research. OpenAI Codex developed the proofs and verification in two coordinated sessions. The [row verification work](https://github.com/nazeeh111/open-physics/commit/12da75eb1704b1222c494feafbda83646c805115) supplied the larger assembly, selection test, area computation and integrated theorem. The companion work supplied the earlier purity and product arguments, checked source reconstruction and computed the omitted radius and areas independently.
