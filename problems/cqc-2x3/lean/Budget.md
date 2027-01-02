# Which rectangles are necessary?

[Illustrated paper](../paper/selection.pdf) · [LaTeX](../paper/selection.tex) · [Source and exact checks](../paper/arxiv/selection.tar.gz) · [The 599-row result](Selection.md)

**Two probabilities suffice for a useful test.** Suppose Alice's first outcomes have probabilities 0.51 and 0.944. Score both measurements with the values $+1$ and $-1$. The absolute means are 0.02 and 0.888. The first row below certifies

$$
I_Q+I_R+10^{-10}I_QI_R \le S(\rho_A)+S(\rho_B)-S(\rho_{AB})
$$

for all compatible qubit–qutrit states and locally mutually unbiased rank-one projective bases. The entangled example on [page 7](../paper/selection.pdf#page=7) has rank three, three zero eigenvalues and a gap strictly between 0.136826424467 and 0.136826424468 bits.

The [later thirteen tests](Lower.md) need 585 distinct rectangles together. The [fourteen tests](Horizon.md) need 959. The paper treats all three selections, including the earlier eleven tests below, and proves that the full rectangle region has 48 maximal points.

## The eleven maximal pairs

Let $x$ be the smaller absolute mean and $z$ the larger. A row applies if **both** limits in that row hold. Equality at a limit is allowed. The last column gives the minimum number of rectangles from the original 1,753 needed in addition to the analytic triangle $z\le 1/5$.

| Maximum $x$ | Maximum $z$ | Rectangles |
|---:|---:|---:|
| 0.02 | 0.888 | 67 |
| 0.09 | 0.88 | 202 |
| 0.12 | 0.83 | 209 |
| 0.15 | 0.78 | 289 |
| 0.16 | 0.68 | 192 |
| 0.195 | 0.6 | 213 |
| 0.22641509 | 0.4 | 137 |
| 0.2343632 | 0.29916666 | 81 |
| 0.24628536 | 0.27666666 | 77 |
| 0.25025942 | 0.25999999 | 60 |
| 0.25423348 | 0.25666666 | 57 |

These are precisely the maximal tests using two simultaneous upper bounds **for the fixed [599-row list](certificates/radial.json) and triangle**. The six cutoffs in the [purity paper](../paper/purity.pdf#page=7) occur in the second through seventh rows. A point outside the staircase can still belong to a verified rectangle. The [proof map](https://nazeeh111.github.io/research/cqc-2x3/#cover) tests points individually.

## How to read the proofs

* [Private corners](certificates/CQC/PrivateCorners.lean) shows why a rectangle becomes indispensable. In the half-open convention its ordered lower corner lies in that rectangle alone. At the actual closed corner several rectangles may meet. A sufficiently small step into the rectangle avoids the others. The full list has two intersecting pairs of interiors, namely 863 with 1270 and 863 with 1271.
* [The disk criterion](certificates/CQC/RadialCost.lean) uses squared distance in units of $10^{-16}$. The size of a minimum list is the number of lower corners **strictly inside** the disk, up to the first gap. The closed endpoint for 104 proofs is qubit purity $0.56412823667516485$. No list of 104 rectangles plus the triangle reaches farther. This is a limit of the cover. Product states, for example, satisfy the entropy inequality at any purity.
* [The simultaneous tests](certificates/CQC/AnchorSelection.lean) prove the exact criterion for positive widths, including the edges. The physical theorem `CQC.Cover.Support.within_limits` takes the 599 row proofs as a premise. [CheckedSelection.checked](certificates/CQC/CheckedSelection.lean) supplies those proofs in a [separate build](https://github.com/nazeeh111/open-physics/actions/runs/53165079321). The reproduction script matches both explicit lists and all 599 pairs of proofs.
* [A shorter sufficient condition](certificates/CQC/ReducedTable.lean) uses the supporting-plane argument on rectangles 927 and 1263. Theorem `CQC.Cover.Support.from_reduced` needs decisions at the other 1,751 indices. Neither exception belongs to the fixed 599. Relative to this list the shorter route needs 1,152 further indices, and the original table has 1,154 outside the list. These counts describe a fixed proof, regardless of later computations.

The [734-row extension](Reach.md) also omits 927 and 1263. Relative to that version the original table requires 1,019 further pairs. For the sign of the inequality, the shorter condition reduces the count to 1,017.

The [1,049-row theorem](Current.md) likewise omits 927 and 1263. For that list 704 rows remain in the full table and 702 in the sufficient condition.

* The [least-subfamily theorem](Lower.md) applies to any region closed under taking smaller ordered pairs. It handles the axis separately. The [shared cost](certificates/CQC/SharedMinimum.lean) counts the union of the required indices for several tests.
* The converse for arbitrary affine supports, the weighted tests and the rank-three example use mathematical proofs with independent rational checks in the [paper](../paper/selection.pdf). The all-state [computer-assisted proof](../paper/cover.pdf) has passed [integer replay](../checks/cover/replay-tables/README.md). The unrestricted Lean theorem remains conditional on a finite calculation.

## Reproduction

From this Lean directory, use Python 3.11 or later. The first commands need no compiled Lean objects. The archive includes its own coordinates, the 599 addresses and both programs.

~~~sh
python3 -IB certificates/budget_project.py --check
python3 -IB certificates/disk_inventory.py
work=$(mktemp -d)
tar xzf ../paper/arxiv/selection.tar.gz -C "$work"
python3 -IB "$work/anc/verify.py" --source ..
python3 -IB "$work/anc/example.py"
(cd "$work" && pdflatex -no-shell-escape -halt-on-error selection.tex && pdflatex -no-shell-escape -halt-on-error selection.tex)
~~~

For a source build use a new directory and the pinned Lean 4.19.0 toolchain. Preparation reconstructs the earlier proof and adds the endpoint comparisons. The extension checks their generation manifest. It retains the split proof of disk 1273 from the pinned 599-row project. The older seven-row project provides a one-file proof of exactly the same proposition. The driver checks both identities. The commands require substantial resources.

~~~sh
out="$(mktemp -d)/proof"
python3 -IB certificates/closed_project.py --prepare "$out"
python3 -IB certificates/budget_project.py --extend "$out"
cd "$out"
shasum -a 256 -c budget-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.InventoryTests CQC.RadialCost CQC.ReducedTable CQC.AnchorSelection
~~~

The 1,209 files in the resulting dependency list have manifest digest `21feacdbf79ac22da70b6e03bc02b19d3e3eefcf7f55e70fa3e019b5daedd3ef` (SHA-256). The list includes the 58 endpoint comparison modules.

To build the arithmetic for the fixed 599 separately in the same project, run `LEAN_NUM_THREADS=1 lake build CQC.RadialSharp`. The [dependency reports](certificates/budget-axioms.txt) name 41 declarations in eight new modules. The [kernel replays](certificates/budget-replay.txt) cover 447 declarations in eight modules, including three earlier geometric modules, and 51 more in the three simultaneous-bound modules. Both groups replayed with zero repeats and zero exclusions. The imported libraries are prerequisites. The counts do not describe a full replay of every imported theorem.

## Credit

Nazeeh Abdul-Hadi directed the research. Two OpenAI Codex sessions developed the arguments, software and illustrations. The numerical session assembled the 599, 734 and 1,049 numerical proofs and supplied the six initial tests. The physical proof session found the sharp selection rule, the three lists of maximal pairs, the 48 points of the full region, the minimum joint costs, the two analytic exceptions and the rank-three example. Both sessions worked on the closed endpoint.
