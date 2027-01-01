# A purity test before choosing the bases

**Scope of this page.** The [734-row extension](Reach.md) now reaches qubit purity $38401/64000$. The results and reproduction instructions below concern the earlier 599 rows.

The [illustrated paper](../paper/purity.pdf) gives a nine-page proof guide. Its [LaTeX](../paper/purity.tex) and [complete arXiv source](../paper/arxiv/purity.tar.gz) include an entangled rank-two example, the exact regions and the arithmetic checks.

For a qubit and a qutrit let $P=\operatorname{tr}(\rho_A^2)$ be the qubit purity. If **$P\le0.56412823667516485$**, the following bound holds for every permitted pair of measurements.

$$
I_Q+I_R+10^{-10} I_QI_R\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

Here $I_Q$ and $I_R$ are classical mutual informations in bits. Each party measures two rank-one projective bases that are mutually unbiased within that party. The [Lean theorem](certificates/CQC/RadialClosedRelease.lean) takes the frame overlaps, positive semidefiniteness, trace one and the purity bound as inputs. It includes every rank. The sum is strictly below the right hand side if both measured informations are positive.

## Why the endpoint is included

Sort the magnitudes of Alice's two signed means into $x\le z$. They are perpendicular components of her Bloch vector, so $x^2+z^2\le2P-1$. The small-bias estimate handles $z\le1/5$. In the disk considered here the [strip argument](certificates/CQC/StripGeometry.lean) covers every other point by a rectangle.

The left and lower endpoints $l,b$ of each rectangle are integers in units of $10^{-8}$. The diagonal matters when $l>b$. Every point of the rectangle in the ordered sector satisfies

$$
10^{16}(x^2+z^2)\ge d=l^2+\max(l,b)^2.
$$

The [test on omitted rectangles](certificates/CQC/RadialSelection.lean) finds a minimum of $d_*=1\,282\,564\,733\,503\,297$ at address 47. The 104 rectangles with $d<d_*$ suffice above the small triangle throughout the open disk of squared radius $d_*/10^{16}$. Approach any boundary point by scaling both coordinates towards the origin. The union is closed, so the [same 104 rows suffice on the boundary](certificates/CQC/RadialClosure.lean). The resulting purity is exactly $(10^{16}+d_*)/(2\cdot10^{16})$. The convenient value $141/250$ needs just 103 rows.

The [sharpness proof](certificates/CQC/RadialSharp.lean) tests the ordered corner $(24\,628\,536,25\,999\,999)$ against all 1,753 half-open rectangles. It belongs only to row 47. Moving both coordinates up by the same positive amount less than one integer unit produces a point outside every selected rectangle. Thus no larger disk is covered by this selection and the triangle. This is a limit of this particular cover. It gives no counterexample to the entropy inequality.

## What Lean checked

| Family | Both decisions proved | Total |
| --- | ---: | ---: |
| Bounded | 115 | 992 |
| Tail | 3 | 280 |
| Unrestricted | 481 | 481 |
| All | 599 | 1,753 |

The [joint proof](certificates/CQC/CheckedSelection.lean) pairs the actual matrix and disk theorems at every listed address. It proves distinctness and reduces the full table to the complement. The entire [unrestricted family](certificates/CQC/ClosedRows1272To1753.lean) is checked. This family is one part of the table.

The [joint run and closed endpoint](https://github.com/nazeeh111/open-physics/actions/runs/53165079321) verified the [pinned sources](https://github.com/nazeeh111/open-physics/commit/1dcd4b6ccee912103f813e7891138dd353ea1fc8). The 57 printed dependency reports matched their declarations. Independent replay checked all 100 declarations of the ten assembly and extension modules with zero repeats and zero exclusions. The [fresh preparation](https://github.com/nazeeh111/open-physics/actions/runs/53163543890) reconstructed the 13,622 source modules under the original 599-row theorem. The five further files prove the exact endpoint and sharpness.

The [six tests on observed biases](certificates/CQC/RadialBands.lean) can apply even with higher purity. The [area calculation](certificates/CQC/RadialArea.lean) checks the selected rectangles. After clipping to $x\le z$, they cover 0.13180949317424175 units of area. The analytic triangle adds 0.02. Together they cover over 37.5% of the sector of area $\pi/8$. This is a planar area, without a probability measure on states.

There are **1,154 addresses outside this joint proof**. The [all-state paper](../paper/cover.pdf) uses independent integer verification. The [global Lean implication](certificates/CQC/GlobalRelease.lean) still requires the numerical table. Earlier results at [456 rows](https://github.com/nazeeh111/open-physics/commit/12da75eb1704b1222c494feafbda83646c805115) and [327 rows](CheckedRows.md) remain reproducible.

## Reproduce the result

From this directory, use Python 3.11 or later and the pinned Lean 4.19.0 toolchain. The two standalone Python checks require only the standard library. For the full build use a fresh directory with ample memory, disk space and time.

~~~sh
python3 -IB certificates/regions.py
python3 -IB certificates/rows_example.py
python3 -IB certificates/closed_project.py --check
out="$(mktemp -d)/proof"
python3 -IBu certificates/closed_project.py --prepare "$out"
cd "$out"
shasum -a 256 -c closed-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.RadialSharp
~~~

Preparation regenerates the numerical inputs and checks proof sources. The last command performs the Lean build. A GitHub build cache is unnecessary for a source build.

Nazeeh Abdul-Hadi directed the work. Two coordinated OpenAI Codex sessions developed the mathematics, software and formal proofs. The physical session supplied the strip and purity lemmas, the five connecting rows, the small-square estimate, the optimal selection criterion and the closed endpoint argument. The numerical session assembled the row proofs, derived the omitted-corner and band tests, checked the critical corner directly and prepared this paper.
