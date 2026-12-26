# From the rectangle files to scalar inequalities

[Tile reduction](Tiles.md) · [Interval arithmetic](Grid.md) · [Recorded trial formulas](CQC/TileRead.lean) · [Dependency report](records-axioms.txt)

The [recorded reduction](CQC/TileExact.lean) gives sufficient conditions on the particular trial coefficients stored in the archive. A rectangle is checked at real coordinates $u,v\in[0,1]$. The two qubit means are affine functions $x=x(u)$ and $z=z(v)$ of these coordinates. The trial tests are required when $0<x\le z$ and $x^2+z^2<1$. The resulting implication to the full inequality still requires continuous estimates within the rectangles.

## Reading the data

[TileEntry](CQC/TileEntry.lean) checks strict positive widths, the position of the upper right corner inside the disk and the positive left endpoint required for bounded trials. [TileIndex](CQC/TileIndex.lean) assigns a fixed position to each comparison. For a bounded trial the forward orientation is stored first. For an unrestricted or tail trial, the comparison weight is the symmetric matrix with upper triangle $(a,b,d)$. The diagonal entries are unsigned. The kernel checks $b^2\le ad$ for every stored triple, including those used for padding. The four vertices in each column have order $(0,0),(0,1),(1,0),(1,1)$. The value of a column is

$$
  a+u(c-a)+v(b-a)+uv(d-b-c+a).
$$

This is a convex combination with the usual bilinear weights. [TileWeights](CQC/TileWeights.lean) proves that positive semidefiniteness is preserved, including zero matrices and singular rank-one weights. Thus the [local comparison](CQC/TileRoute.lean) needs no further estimate for the cone of weights.

The [integer reader](CQC/TilePacked.lean) divides each coefficient by $10^{11}$. An unsigned weight or a signed trial parameter uses 64 bits. For the latter, the low bit gives the sign and the other bits give the magnitude. A matrix uses three 42-bit fields for $a,|b|,d$, with the sign of $b$ in bit 126. Each integer column starts at its least significant end. The [independent decoder](certificates/read_tiles.py) checks the source digest, the widths, inactive zeros, signs, determinant inequalities, entry labels and all the original arrays. It reads the existing geometric lists directly from [CoverData](CQC/CoverData.lean).

| Trial | Rectangles | Active weights at vertices | Scalar entries including parameters |
| --- | ---: | ---: | ---: |
| Bounded | 992 | 224,488 scalars | 438,760 |
| Tail | 280 | 8,848 triples | 53,424 |
| Unrestricted | 481 | 28,956 triples | 177,296 |
| Total | 1,753 | | 669,480 |

The 250 slices contain 5,421 rectangle visits. Some records occur in several slices. Matching the slices to the geometry and checking the interpolation rule are separate from checking the scalar predicates inside the rectangles.

## The three tests

[TileModel](CQC/TileModel.lean) builds the moments, scores and two bounded trials. [TileRead](CQC/TileRead.lean) constructs the unrestricted and tail trials. The divisions by $x$ and $x^2$ cancel in the column and cost identities, which use the hypothesis $x>0$. Points on the fair axis are handled separately. [TileChecks](CQC/TileChecks.lean) proves the remaining implications from the scalar inequalities. The names of those predicates are `BoundedChecks`, `FreeChecks` and `TailChecks`.

[JetPatch](CQC/JetPatch.lean) and [JetWeight](CQC/JetWeight.lean) give enclosures of the means, all trial parameters, both orientations of a scalar weight and all three components of a matrix weight at one common normalized point. [JetTree](CQC/JetTree.lean) proves that any finite binary subdivision suffices if every leaf passes a sound check. The two closed children meet at the split, even for an interval of zero radius. [TileLeaves](CQC/TileLeaves.lean) applies this rule to the recorded data. It requires a proof of the leaf test's soundness and a successful run on the selected tree.

## Reproduction

From the Lean directory with the pinned dependencies available, use an empty temporary directory for the generated files.

```sh
lake build CQC.TileLeaves
lake env lean -DwarningAsError=true RecordsAcceptance.lean > records.actual
cmp records.actual records-axioms.txt
tmp=$(mktemp -d)
python3 -IB certificates/tiles.py ../checks/cover/tiles "$tmp/CQC"
python3 -IB certificates/record_controls.py ../checks/cover/tiles "$tmp/CQC"
(cd "$tmp/CQC" && shasum -a 256 *.lean) > "$tmp/manifest"
cmp "$tmp/manifest" certificates/tile-source.sha256
```

The [negative controls](certificates/record_controls.py) alter a trial sign, an orientation weight, a matrix sign, an unused high bit, an atom index and a rectangle visit in temporary copies. Each must be rejected. The [dependency audit](RecordsAcceptance.lean) covers the generic proofs. Generating the records and comparing their checksums alone does not prove any Lean theorem about those files.
