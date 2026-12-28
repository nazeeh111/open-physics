# Two adjoining unrestricted rectangles

[Proof](certificates/CQC/VerifiedU01.lean) · [Dependencies](certificates/entry-u01_0001-axioms.txt) · [Replay](certificates/entry_replay.py) · [Fixed-mean limit](ClosedEntry.md)

## What Lean verifies

Let $x\le z$ be the ordered absolute means of the two qubit scores, each taking values $1,-1$. The first entry of the unrestricted group U01 has the closed rectangle

$$
   0\le x\le 1/100,\qquad 59/160\le z\le 3/8 .
$$

In the namespace `CQC.Cover.Boxes.Recorded.U01`, `accepted` checks a pair of certificates for this entry. The [matrix proof](certificates/CQC/MatrixU01At0001.lean) uses the whole rectangle and all nine controls of both matrices. The [disk proof](certificates/CQC/DiskUProved.lean) uses distinct subdivisions for the two directions. The [common checker](CQC/RectangleWitness.lean) accepts the original line certificates, typed cells, and cells read from a checked text representation.

`verified` proves all the trial conditions on the entry with **no hypotheses**. It includes the signed moments, auxiliary costs and pivot conditions. Its conclusion concerns the trial on admissible coordinates. The physical conclusions `regional` and `quantitative` also take the [fixed comparisons](RectCatalog.md) as an input. Neither requires anything about the remaining rectangles.

The [all-rank theorem](certificates/CQC/FirstRegion.lean) now supplies the [77 fixed comparisons](FixedComparisons.md) as well. It proves the sign, classifies equality and gives a quantitative bound with no remaining certificate hypothesis. The [replay guide](PhysicalReplay.md) gives the exact statements and commands. At $x=0$ the sign follows from the [fair case](Sector.md) and the lower bound follows from [an inward limit](CQC/ClosedAxis.lean). On the entire closed rectangle the gap $G_2$ in bits and the [variance reserve](CQC/CoverBasis.lean) satisfy

$$
 (\ln 2) G_2 \ge V/400000000 .
$$

The [limit proof](CQC/FixedMeans.lean) keeps both signed means fixed. This is essential when moving toward the interior by adding white noise would leave the rectangle.

## Two rectangles with a common edge

The [joint proof](certificates/CQC/VerifiedEleven.lean) adds entry 11 from group U01. Its higher endpoint in $x$ is four times that of the first entry.

| Record | Smaller absolute mean $x$ | Larger absolute mean $z$ |
|---|---|---|
| U01 0001 | $[0,1/100]$ | $[59/160,3/8]$ |
| U01 0011 | $[0,1/25]$ | $[3/8,2/5]$ |

In the namespace `Eleven`, `verified` supplies all conditions on the second entry. Its [matrix proof](certificates/CQC/MatrixU01At0011.lean) uses 18 controls. Its [disk proof](certificates/CQC/DiskPairU01_0011.lean) checks 16 forward cells and 17 reverse cells, starting with the original strings.

The lemma `covered` chooses a valid entry throughout the union. If $x\le 1/100$, one may take the full interval $59/160\le z\le 2/5$ and split it at $3/8$. For $1/100<x\le 1/25$ one needs $3/8\le z\le 2/5$. The common edge belongs to both records. The [combined report](certificates/entry-u01_0011-axioms.txt) covers the two trials, their conversion to the original means and the estimates conditional on the fixed comparisons. The [final application](certificates/CQC/RegionalRelease.lean) supplies those comparisons and proves the quantitative estimate on the boundary as well. The [replay guide](PhysicalReplay.md) includes the command for the full union.

## Independent tests on complex states

The [rational check](certificates/entangled_entry.py) tests the entropy conclusion directly. Let $a,b$ be signed qubit means and put $y=1/4$, $d=(1+b)/2$,

$$
 u=\frac{a+iy}{2\sqrt d},\qquad c=\sqrt{1-d-|u|^2},
 \qquad A=\begin{pmatrix}\sqrt d&0&0\\ u&c&0\end{pmatrix}.
$$

Use the normalized pure state with coefficient matrix $A$, taking the row as the qubit index. Its qubit marginal is $D=AA^*$, with trace one and determinant $dc^2=(1-a^2-y^2-b^2)/4>0$. Let $P_m$ project onto the first $m$ qutrit coordinates, for $m=2,3$. The states

$$
 \rho_t=(1-t)|A\rangle\langle A|+tD\otimes P_m/m
$$

are positive semidefinite with trace one and the same qubit marginal. The first setting uses Hadamard and computational bases, and the second uses computational and Fourier bases. The qubit means are $a,b$. The unnormalized Fourier columns have Gram matrix $nI$ and entries of modulus one, giving the two required squared overlaps after normalization.

Write $p,q=(1\pm\sqrt{a^2+y^2+b^2})/2$ and $k=1-t+t/m$. Choose Schmidt bases inside the support of $P_m$. In the span of the two paired Schmidt vectors the joint matrix is

$$
 \begin{pmatrix}
   kp &(1-t)\sqrt{pq}\\
   (1-t)\sqrt{pq}&kq
 \end{pmatrix}.
$$

The remaining eigenvalues are $tp/m$ and $tq/m$, each repeated $m-1$ times, and $2(3-m)$ zeros. At $t=0$ the spectrum is exactly $1,0,0,0,0,0$. For $t>0$ the paired block has positive determinant $pq(k^2-(1-t)^2)$, so the rank is $2m$. In the partial transpose the block on the two unpaired Schmidt vectors has determinant $pq((t/m)^2-(1-t)^2)$, which is negative at $t=1/2$. A separable state would have positive semidefinite partial transpose, by transposing the factors of each product. Thus these mixed examples are entangled.

The sample uses both signs on each edge, omitting the duplicate sign of zero. The interior pair has absolute values $(1/200,119/320)$. There are sixteen signed pairs, each giving one pure state, two entangled mixtures at $t=1/2$, and two products at $t=1$. The check certifies $G_2>37/100$ bit on all 32 entangled mixtures. This bound is specific to the examples.

### The common edge at $z=3/8$

The optional `--both` test also samples the adjacent rectangle $0\le x\le 1/25$, $3/8\le z\le 2/5$. It adds all sign choices for

$$
 |a|\in\{0,1/100,1/50,1/25\},\qquad |b|\in\{3/8,31/80,2/5\}.
$$

These give $7\cdot6=42$ signed pairs. Six are already in the first sample, all on the common edge. Thus the combined test uses $16+42-6=52$ pairs. It checks 52 pure states, 104 entangled mixtures and 104 products. For **all 104 mixtures** the rational calculation certifies $G_2>9/25$ bit. In the numerical comparison the smallest mixed gap is about $0.36242$ bit. The stronger $37/100$ lower bound above is retained only for the first sample. Neither sample supplies a uniform positive gap on a rectangle. In particular, the products have zero gap.

Square roots are enclosed by integer squares. The logarithm calculation reduces each positive probability to $v\in[1,2)$ by powers of two. It expands $\ln v$ in $w=(v-1)/(v+1)$, with remainder after $n$ terms at most $2w^{2n+1}/((2n+1)(1-w^2))$. Zero masses are omitted exactly. The calculation rejects an interval touching zero unless it is identically zero. The [optional readback](certificates/entangled_readback.py) constructs the complex six-dimensional matrices, takes both partial traces and diagonalizes the states numerically. The interval bound is independent of that calculation.

## Reproduction

From the pinned Lean project, use new output directories. The [domain checks](MatrixTrials.md) and [disk tests](DiskChecks.md) describe the separate inputs and how to regenerate them.

~~~sh
lake build CQC.RectangleWitness
tmp=$(mktemp -d)
lake env lean -s131072 -DwarningAsError=true WitnessAcceptance.lean > "$tmp/witness.txt"
cmp witness-axioms.txt "$tmp/witness.txt"
lake env python3 -IB certificates/entry_replay.py "$tmp/entry" --entry U01_0001
lake env python3 -IB certificates/entry_replay.py "$tmp/both" --entry U01_0011
python3 -IB certificates/entangled_entry.py ../checks/cover/tiles
python3 -IB certificates/entangled_entry.py ../checks/cover/tiles --both
~~~

The exact calculation uses only the Python standard library. The optional numerical comparison requires NumPy.

~~~sh
python3 -IB certificates/entangled_readback.py
python3 -IB certificates/entangled_readback.py --both
~~~

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the two coordinated proofs of the disk and matrix conditions, the fixed-mean transfer and the independent tests. The [paper](../paper/cover.pdf) gives the full computer-assisted result and credits the underlying contributions.
