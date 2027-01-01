# A purity test that works for all choices of bases

For a state on a qubit and a qutrit, let $P=\operatorname{tr}(\rho_A^2)$ be the purity of the qubit. **If $P\le9/16$, Lean proves**

$$
I_Q+I_R+10^{-10} I_QI_R\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
$$

Here $I_Q$ and $I_R$ are the ordinary classical mutual informations, in bits, obtained in the two settings on separate copies. The bases are mutually unbiased within each party. The [theorem in terms of matrices and probabilities](certificates/CQC/RadialRelease.lean) takes only those overlap conditions, positive semidefiniteness, trace one and the purity bound. It works for any rank. If both measurements carry positive information, their sum falls strictly short.

## Why purity is enough

Sort the two absolute qubit biases into increasing order $x\le z$. They are magnitudes of two perpendicular components of the Bloch vector. Their squared sum is at most $2P-1$. The purity bound therefore puts every allowed pair of biases inside the disk $x^2+z^2\le1/8$.

Use the earlier analytic estimate if $z\le1/5$. Above that square, the [strip argument](certificates/CQC/StripGeometry.lean) places the point in a physical rectangle or gives $x^2+z^2\ge851/1000$. The latter is impossible in this disk.

For a rectangle with left and lower endpoints $l,b$ in units of $10^{-8}$, every point inside it satisfies

$$
10^{16}(x^2+z^2)\ge l^2+\max(l,b)^2 .
$$

The maximum matters at the diagonal. The [kernel check](certificates/CQC/RadialSelection.lean) shows that each omitted address has a lower bound of at least 1,252,595,545,974,728. This exceeds the required 1,250,000,000,000,000. Row 50 attains the first number and makes a deliberate negative control fail at exactly that cutoff. A failed coverage test says nothing about the sign of the entropy gap there.

The [analytic implication](certificates/CQC/RadialPhysical.lean) joins the [geometry](certificates/CQC/RadialCore.lean) to the quantitative entropy bound. The [six-band argument](certificates/CQC/RadialBands.lean) gives a second sufficient test for later selections. It treats shared boundaries by closedness.

## What the verified count means

| Family | Paired rows in this build | All rows |
| --- | ---: | ---: |
| B | 12 | 992 |
| T | 3 | 280 |
| U | 441 | 481 |
| Total | 456 | 1,753 |

The [combined proof](certificates/CQC/CheckedSelection.lean) uses both actual numerical theorems at every listed address. It proves distinctness and gives an equivalence for the complement. The [Linux run](https://github.com/nazeeh111/open-physics/actions/runs/53137556746) imported 2,253 previously verified objects and 4,970 additional row modules. An independent kernel replay checked all 42 declarations of the four new modules. Zero declarations were repeated or excluded. The 23 dependency reports matched their names and used only the ordinary Lean foundations. The [earlier result](CheckedRows.md) remains reproducible at its original pins.

The [area calculation](certificates/CQC/RadialArea.lean) tests the same ordered list, its endpoints and all pairs of interiors. After clipping each rectangle to $x\le z$ the area is 0.1178232784807248. The analytic triangle adds 0.02. Together they cover over 35% of the sector of area $\pi/8$. This is a geometric proportion, with no probability distribution on quantum states.

There are **1,297 remaining addresses** in the full table. The unrestricted [computer-assisted proof](../paper/cover.pdf) used independent integer verification. Its [global Lean version](certificates/CQC/GlobalRelease.lean) still has a finite numerical premise.

## Reproduce from source

From this directory with Python 3.11 or newer, use a new output directory and the pinned Lean 4.19.0 toolchain.

~~~sh
python3 -IB certificates/radial_project.py --check
out="$(mktemp -d)/proof"
python3 -IBu certificates/radial_project.py --prepare "$out"
cd "$out"
shasum -a 256 -c radial-source.sha256
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.RadialRelease
~~~

The first command checks stored sources and reports. Preparation regenerates the numerical inputs and matches the source for each additional proof. Only the last command asks Lean to build the theorem. A fresh proof build can take substantial time and memory. The proof requires no GitHub cache, external decoder or additional axiom.

Nazeeh Abdul-Hadi directed the investigation. Coordinated OpenAI Codex sessions supplied the mathematical arguments, software and checks. The physical session contributed the strip theorem, qubit purity identity, five connecting rows, small-square product estimate and its use on the first region. This branch contributed the arithmetic assembly and the test on all remaining lower corners. See the [earlier paper](../paper/rows.pdf) for prior work, the first 327 certificates and a rank-two example.
