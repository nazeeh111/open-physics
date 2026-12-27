# Moment inequalities on a closed rectangle

[Recorded data](Records.md) · [Signed matrix](CQC/JetMoment.lean) · [Integer reduction](CQC/CornerSchur.lean) · [Dependency report](corner-axioms.txt)

The moment inequalities for both bounded trials, the reverse tail trial and the reverse unrestricted trial have an exact corner test. The forward unrestricted trial has a different formula involving a varying atom entry. The [remaining hypotheses](CQC/CornerResidual.lean) separate that entry, the two main matrix tests and the disk estimates.

## Eliminating two coordinates

Write $h>0$ for the trial weight, $U,V$ for the two symmetric three by three blocks and $j,l$ for the two columns. For each $s\in\{-1,1\}$ the real form to be tested is

$$
 F_s(v,a,b) = v^\top (U+sV)v + 2a j^\top v + 2b l^\top v
       + h \left(\frac{45}{11}a^2 - \frac{90s}{11}ab + \frac{675}{44}b^2\right).
$$

Put $J=j^\top v$ and $L=l^\top v$. Define the three by three matrix

$$
 H_s=45h(U+sV)-11jj^\top-4(l+sj)(l+sj)^\top .
$$

The identity used by Lean is

$$
 45h F_s(v,a,b) =
 v^\top H_s v + \frac{(45h(a-sb)+11J)^2}{11}
                + \frac{(45hb+4(L+sJ))^2}{4}.
$$

In particular $H_s\succeq0$ suffices. All terms in $H_s$ are homogeneous of degree two in the stored data. Clearing the common denominator $10^{11}$ therefore requires only integer arithmetic.

For the upper triangle $(a,b,c,d,e,f)$ of $H_s$, in row order, set $r=ad-b^2$, $t=ae-bc$, $u=af-c^2$. The tests

$$
 a>0,\qquad r>0,\qquad t^2\le ru
$$

suffice by completing the square twice. Equality at the final test is allowed. The Lean control `zero_pivot` checks a null third direction and rejects a nonzero coupling into that direction. The test is sufficient and can reject semidefinite inputs whose earlier pivots vanish.

## Interpolation

Each of $h,j,l,U,V$ in these four trials is affine in the unnormalized data. With the test vector fixed, $F_s$ is linear in the same data. For a convex combination of two inputs with positive weights $h$, its value is the corresponding convex combination of values. Applying this argument in both variables proves the inequalities at every point of the closed rectangle. Only then is the result divided by the interpolated $h$.

[CornerInteger](CQC/CornerInteger.lean) proves the integer test. [CornerConvex](CQC/CornerConvex.lean) gives the interpolation argument. [CornerTable](CQC/CornerTable.lean) and [CornerLayout](CQC/CornerLayout.lean) specify and verify the four layouts. [CornerWhole](CQC/CornerWhole.lean) also propagates the scalar sign tests. The implication `restricted` in [CornerResidual](CQC/CornerResidual.lean) takes the geometry equality, the corner tests and the remaining inequalities as inputs.

## Independent numerical check

The [integer replay](certificates/corner_moments.py) works on the original arrays. It scales the five by five matrix by $44\cdot10^{11}$ and performs fraction-free elimination in its original coordinate order. The three by three Schur formula is not used in this calculation. Singular and indefinite controls fail the strict positive definiteness test.

| Family | Vertex trials | Signed matrices | Scalar sign tests |
| --- | ---: | ---: | ---: |
| Bounded | 7,936 | 15,872 | 15,872 |
| Tail | 1,120 | 2,240 | 3,360 |
| Unrestricted reverse | 1,924 | 3,848 | 7,696 |
| Total | 10,980 | 21,960 | 26,928 |

Run from the Lean directory with the pinned dependencies.

```sh
lake build CQC.CornerResidual
lake env lean -DwarningAsError=true CornerAcceptance.lean > corner.actual
cmp corner.actual corner-axioms.txt
python3 -IB certificates/corner_moments.py ../checks/cover/tiles
```

The [acceptance file](CornerAcceptance.lean) audits the general theorems. The [archive replay](RectangleChecks.md) checks the concrete arrays in the Lean kernel. The Python calculation above is an independent check.
