# Exact checks on a complex span

The question here is whether a nonzero vector of the given span could be missed by a hypothetical seven-qubit code, its spin reversal and all their two-qubit Pauli images. The checker's conclusion concerns that span. It does not decide whether the code exists.

With Python 3.10 or later, run these commands from the directory containing `checks` and `audit`. No additional packages, solver or network access are needed.

~~~sh
python3 -IB checks/graph.py checks/example.json --verify --explain
~~~

The example has four columns. The output excludes **every nonzero complex combination**. There are 15 entangled constraints among sites 1 through 6. The 35 evaluations check a fourth-degree polynomial identity on sites 0 and 1. None of the six pairs involving site 0 has a common vanishing bra.

## Save and check a record

~~~sh
python3 -IB checks/graph.py checks/example.json > result.json
python3 -IB audit/graph.py checks/example.json result.json
~~~

To avoid a local copy, pipe the first output into the second command and replace `result.json` there with `-`. The generator also accepts `-` in place of the input file. The flag `--verify` checks the generated record in memory. A nonzero exit indicates bad input, a failed verification or an execution error. For valid inputs, inspect the reported status.

| Status | Reason | Meaning |
| --- | --- | --- |
| `excluded` | `connected` | A common spanning tree on all seven sites suffices. |
| `excluded` | `six_and_singular` | A common six-site tree and identically vanishing four-row minors suffice. |
| `inconclusive` | `rank_four_found` | One combination has full joining rank. Other combinations may still be excluded. |
| `inconclusive` | `no_common_six` | No six-site tree was common to the generators. Individual vectors may have additional edges. |

### Supply your own states

Choose one top-level key.

* `columns` holds a nonempty list of maps. Each key is a seven-bit string. Unlisted amplitudes are zero. For example `{"columns":[{"0000000":1,"1111111":["1/3",-1]}]}` gives one state.
* `rows` holds 128 equally long, nonempty lists of entries. Their order runs from `0000000` through `1111111` as binary numbers.

In both formats **the leftmost character is site 0**. A real component is a JSON integer or a quoted integer or fraction with positive denominator. A pair `[real, imaginary]` gives a complex value. Use exact values. Booleans, decimals, duplicate keys and zero generators are rejected. Generators may be dependent and need no normalization.

Use decimal integers or quoted fractions within your Python installation's input conversion limit. Output bra components with magnitude at least $2^{1024}$ are signed hexadecimal strings such as `"0x..."` or `"-0x..."`. This keeps large derived values exact even when they would exceed the decimal conversion limit. The verifier decodes these automatically. No global interpreter limit is disabled.

### Read the proof data

The input digest is SHA256 over the exact bytes. The 21 joint ranks use lexicographic site pairs. For each pair, concatenate all four-by-32 matrices horizontally and compute one rank. Each edge records the two sites followed by a row in order `00, 01, 10, 11`. Its four Gaussian integers are the actual coefficients of the bra. Multiply them directly by the input entries with no additional conjugation. Each contraction is zero, and the determinant of the reshaped row is nonzero.

For a common six-site component the calculation keeps the earliest independent generators. Each column is scaled to relatively prime integer real and imaginary parts with first nonzero entry positive real. The verified rank-four `sample`, when present, gives four indices into this normalized basis, with repetitions. All indices start at zero. A positive exclusion at six sites requires all combinations of four basis indices with repetitions. The grid includes interior points and boundary points.

The verifier checks the input digest and bra equations. It obtains ranks by realification and decides the four-row identity by multiplying polynomial exterior products. This is independent of the generator's interpolation. It also checks the first full-rank sample on an inconclusive result. The record is a claim to verify against its input. An alternative nonzero scaling of a valid bra is harmless.

## Reproduce the paper's calculations

~~~sh
python3 -IB checks/controls.py
python3 -IB audit/fields.py
~~~

The controls include dense local changes with complex coefficients, row and column formats, repeated generators, a large common scalar and an example where each generator has deficient rank yet a sum attains four. The second script checks the scalar estimates, the spin transformation for each of the 361 entries, 630 contraction identities and two small rank examples. The general inequalities and the passage to all complex superpositions are proved in the manuscript.

From the top of the extracted source bundle, run `pdflatex fields.tex` three times. Change to `anc` for the preceding verification commands. From the repository's paper directory, the wrapper `python3 -IB checks/bundle.py --replay --audit` checks the archive contents, builds in a temporary directory and repeats the tests. Use `--match` to compare the PDF byte for byte in the same TeX environment.
