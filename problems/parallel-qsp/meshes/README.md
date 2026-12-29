# How few roots give the best angular spacing?

The degree-56 entropy polynomial has 28 root representatives. Only four are needed to match the spacing of the full list to the precision shown.

| Maximum number selected | Certified lower endpoint | Certified upper endpoint |
|---:|---:|---:|
| 0 | 3.1415926535 | 3.1415926537 |
| 1 | 1.7933876884 | 1.7933876886 |
| 2 | 1.0487454973 | 1.0487454974 |
| 3 | 0.9313744125 | 0.9313744126 |
| 4 through 28 | 0.8265157753 | 0.8265157754 |

[All 636 brackets](certified.csv) · [Entropy input and proof](entropy-28-2-0.json) · [Paper](../paper/mesh.pdf) · [Factorization costs for the same inputs](../joins/)

## Definition

Use one representative from each conjugate pair and half the real multiplicities. Write $z=\cos(\phi+i b)$ with $0\le\phi\le\pi$. Its angle is $\phi$ and its angular height is $|b|$. Adjoin the two endpoints to the selected angles. The cost of a selection is the larger of the maximum height and largest successive angular gap. All entries are in radians. The empty list costs $\pi$.

For each budget the reader bounds the minimum cost among **all** selections of at most that size. Each saved bracket is at most $2^{-30}$ radians wide. The decimal table rounds both endpoints outwards. Of 34 inputs, 20 have a certified upper endpoint at most one for some budget. The remaining 14 have a lower endpoint above one. A future bracket crossing one would be reported as undecided.

The theorem uses the spacing to bound the best product of factor norms. All roots still have to be allocated. A smaller spacing does not guarantee a cheaper optimal split. The [marker problem](../markers/) uses different intervals, tied to the size of the product on the real axis.

## How the verifier rules out a cheaper mesh

The producer sorts approximate angles. Ending a path at the next angle costs the maximum of the previous cost, its new gap and the new height. Keep the best value and a path for each last angle and budget.

The reader does not need this ordering. At a proposed threshold it regards the two endpoints and the low enough roots as vertices, with edges for angular distances within the threshold. Any path crossing from zero to $\pi$ has to cross every gap in its sorted list. For the lower bound the reader allows **every** vertex and edge left possible by rounding, then proves even that graph has no short enough path. For the upper bound all inequalities along one listed path must hold throughout their error intervals. Each block uses its smallest budget for the path and its largest for the exclusion.

The [reader](../software/mesh_check.py) reconstructs the input root disks by [exact arithmetic](../software/verify.py). It uses focal distances, dot products of unit vectors and outward series bounds. The `job` field of the original partition search is unnecessary. On an ill-conditioned new case the verifier can reject an insufficiently accurate root proposal.

## Reproduce

From this directory use Python 3.12 and the standard library.

~~~sh
python3 -BO ../software/mesh_check.py entropy-28-2-0.json
python3 -BOu ../software/mesh_batch.py .
out=$(mktemp -d)
printf '%s\n' '[1,0,-16,0,80,0,-128,0,64]' > "$out/poly.json"
python3 -BO ../software/mesh.py "$out/poly.json" "$out/mesh.json"
python3 -BO ../software/mesh_check.py "$out/mesh.json" --poly "$out/poly.json"
python3 -BOu ../software/mesh_batch.py "$out/meshes" --build
~~~

The example polynomial is $T_4^2$, with coefficients in ascending powers. A supplied `--poly` path binds the certificate to a separate coefficient file. Without that option the input is the polynomial in the record. The batch command reconstructs the original inputs, checks the disk data and compares the entire table, including the rows for zero selected roots. With `--build` it resumes by checking each existing proof and filling missing cases.
