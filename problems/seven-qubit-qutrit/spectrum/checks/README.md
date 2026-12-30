# Checking the pair spectrum

The three text files are integer certificates of inequalities on a hypothetical code. They supply no encoder. A valid proof uses the hypotheses, the linear exchange equations and the positive forms derived in the paper.

Python 3.10 or later with the standard library suffices. Run these commands from the directory containing `checks`, `audit` and `data`. In the source archive this directory is `anc`.

```sh
python3 -IB checks/verify.py
python3 -IB audit/pauli.py
python3 -IB checks/controls.py --mutations
```

The first two commands print matching SHA-256 digests over the sorted, nonzero coefficients of each unweighted direction, and each supplied equation for the split. Each calculation separately uses the multipliers and checks the inequalities. The digests are a way to compare calculations. The mathematical tests use integer arithmetic throughout.

| File | Directions | Equation rank or supplied rows | Required conclusion |
| --- | ---: | ---: | --- |
| `rank2.txt` | 88 | rank 77 | 192 + 100c + 7x > 271/1000 |
| `rank4.txt` | 102 | rank 63 | 47 + 16c > 62/1000 |
| `triple.txt` | 135 | 304 rows | 243b − 4D < 53 |

Both spectral residuals must reduce to zero. The split must print the following integers.

```text
intercept 52934333840581747674460898698525073649302838968320
absolute remainder 6121090226500031493787081364723625556443136
denominator 1000000000000000000000000000000000000000000000000
```

In each case label 0 is the code projector divided by three. Label 1 is the additional projector divided by its rank. Only the split assumes orthogonality between them. Each label-1 slot has even weight, with no support outside the triple in the split calculation.

## Reading a certificate

A spectral file starts with `P rank scale margin`. A split file starts with `M scale`. In a positive row the fields are the tag, the state label, the two shape indices for each group of sites, a positive multiplier and the integer direction. The split alone uses two groups. Within a group the first shape index counts active positions and the second counts alternating pairs. A direction lists coefficients in order of increasing number of copies of the second vector. The count in the last group varies fastest. For the block test the second block follows the first.

The list in the subsection “Why each positive test is valid” gives the meaning of `m q b d c t u`. For `A`, the first two indices are weights in the two groups and the remaining shape indices, if present, are zero. The label is a dash. The two entries of the direction multiply the Pauli expectations of the two states before squaring and summing.

In the split, `E labels word multiplier` records an exchange identity. Break the word of seven digits after the third digit. The two special identities `N` and `W` use the length and cubic trace of the triple. All three kinds of equation allow signed multipliers. The paper gives the complete sign conventions.

## Controls and limits

The last command checks the channel multipliers, the partially transposed three-copy tests on their full support spaces, all six source pairs for the even triple, and direct three-site cubic traces. It also tests explicit input matrices, including a two-dimensional code obtained by fixing two sites of a five-qubit construction. The three-dimensional comparison passes 21 single-site tests and 171 two-site tests, so it must be rejected. An exhaustive binary check uses all 11,811 three-dimensional spaces in seven bits and all 1,395 four-dimensional spaces containing the all-ones word. It recovers the four support types in Table 1. A separate five-by-five comparison checks that the left and right exchange formulas in the two programs differ exactly by the transpose signs. The small complex amplitudes in these controls are Gaussian integers represented exactly. These examples play no part in evaluating the certificates.

With `--mutations` the controls change inputs in memory, never on disk. Both calculations must reject negative multipliers and positive multipliers chosen to spoil a residual. The first checker must also reject an unsupported exchange equation for each of the code, spin and mixed-label cases. The deliberately damaged inputs are never used for an affirmative claim.

All computers and programs here verify finite calculations. The interpretation in terms of spin reversal, tensor ranks, error detection and support remains part of the written proof.
