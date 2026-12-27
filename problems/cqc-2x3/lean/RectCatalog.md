# The fixed comparison catalogue

`CQC.RectCatalog` gives the 77 statements used for the rectangle part of
the argument. It imports the definition of `Comparison` from
`CQC.ScaleTransfer`. All entries are in `CQC.Cover.Boxes.Fixed`.

| Archives | Instances | Domain |
| --- | ---: | --- |
| B01 through B44 | 44 | Both scores in the indicated bands |
| T01 through T09 | 9 | First score unrestricted, second in its band |
| U01 through U24 | 24 | First score unrestricted, second in its band |

For example, `B01.statement` is the comparison for the two full symmetric
matrices `B01.N` and `B01.D`. The skew coefficient is zero for every B
instance. The nonzero entries above the diagonal stand for two occurrences
in the double sum. All zero rows are explicit. The matrices for T and U
come with Lean proofs `nSparse` and `dSparse` for the degree condition used
in the scaling argument. A `statement` is a proposition. This file
establishes the data and sparsity conditions only.

The source data are the integer headers of the qutrit certificates in the
[companion archive](../checks/cover/grams). The indexing and weight
conventions agree with [the comparison verifier](../checks/cover/grams.py).
The measurement-to-comparison reduction is described in
[Comparisons.md](Comparisons.md).

From the Lean directory after installing the pinned dependencies, run

```sh
lake build CQC.RectCatalog
out="$(mktemp -d)"
PYTHONPATH=../checks/cover python3 -B certificates/rectcatalog.py ../checks/cover/grams "$out/RectCatalog.lean"
cmp CQC/RectCatalog.lean "$out/RectCatalog.lean"
python3 -B certificates/rectreadback.py CQC/RectCatalog.lean ../checks/cover/grams
```

The last command reads back all 7,546 matrix entries and every band and
skew parameter. It uses a separate list of positions to recover the integer
headers. These checks detect transcription changes. For the proofs of all 77 claims, see the
[fixed comparisons and replay instructions](FixedComparisons.md).
