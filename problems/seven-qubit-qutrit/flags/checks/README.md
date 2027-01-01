# Testing a proposed span

Start in the seven-qubit project directory or in `anc` from this article's extracted archive. The commands use Python 3.11 or later and its standard library. All example data are generated locally.

~~~sh
python3 -IB flags/checks/examples.py larger > span.json
python3 -IB flags/checks/prune.py span.json
python3 -IB flags/checks/prune.py span.json --json > record.json
python3 -IB flags/audit/verify.py span.json record.json
~~~

Use fresh names for output files. The first solver call prints a short explanation. For a calculation you intend to keep, the JSON call and verifier alone suffice. The input hash binds a record to the exact bytes, including whitespace. The verifier exits unsuccessfully on disagreement and accepts an accurately reported inconclusive test.

## Interpreting a result

The main answer concerns the complex span of your columns **together with their spin reversals**. Spin reversal conjugates all amplitudes and applies a Pauli Y to each of the seven qubits. Any exclusion for that space also excludes the supplied span. When a chart is recovered, `original` in the record or its nested `test` reports which solutions belong to the supplied span itself.

The pair calculation tests the 189 operators of weight two. The full result also requires the 21 single-site operators. A value of `none` excludes the specified solutions throughout the indicated span. A value of `two` or `circle` describes solutions on a sphere in the reconstructed six-dimensional space. A value of `unknown` means the calculation leaves that question open. For `larger` the two pair solutions both fail the first qubit's Z test, and only one of the two lies in the original span.

| Input | What to check |
| --- | --- |
| `free` | Dimension 14 before cuts, 11 after. The quadratic and cubic bounds are 14 and 5. Even the pairs are impossible. |
| `diagonal` | The cubic bound is 14. Adding 22 equations from single-site tests lowers it to 5. The full code is impossible here. The pair test is inconclusive. |
| `larger` | Cubic bound 6. An exact witness in six dimensions settles this case. |
| `open` | Cubic bound 8, both answers unknown at index 0. |
| `unlucky` | The eight-dimensional basis loses rank modulo the prime. The program keeps the original eight coordinates and returns unknown. |

## Input and resumption

Supply a JSON object with exactly one of the following fields.

- `rows` is a 128-row rectangular array with one or more columns. Row zero is `0000000` and row 127 is `1111111` in binary order.
- `columns` is a nonempty array of objects indexed by seven-bit strings. Missing entries are zero. A minimal syntax example is `{"columns":[{"0000000":1,"1010101":["2/3",-1]}]}`.

An entry is an integer, a quoted rational with positive denominator, or a pair `[real, imaginary]` in that format. Each column must be nonzero. The input can be redundant or unnormalized. Python limits decimal integer conversions, typically to 4,300 digits. If a large exact input or output exceeds that limit, parsing or printing can fail before a usable verdict. For trusted data only, an explicit finite limit such as `python3 -IB -X int_max_str_digits=5000` on both commands permits larger integers. Do not round numerical amplitudes to justify an exact exclusion of the unrounded span.

The default uses cut index 0. After an inconclusive trial, `--start 1 --count 3` tries indices 1 through 3 until a decision, each tried index recorded in `steps`. Keep that record with its input and resume at the next unused index through 255. There is no background search. `--no-triples` skips the optional cubic equations from single-site tests. It leaves any final six-dimensional classification unchanged. Trials use SHA-256 only to generate short, reproducible integer coefficients. No inference uses randomness.

## Coverage and verification

- Up to spin dimension six, the calculation uses the exact classifier from `spaces`. Up to a modular upper bound of ten on the alternating kernel dimension the earlier method suffices. A rank obstruction often ends the test immediately.
- The three-cut calculation runs for upper bounds 11 through 18. It stops before a cubic calculation with more than 440 slice coefficients and skips the optional equations above cubic dimension 45. Spin dimension at least 22 or a larger upper bound returns unknown. The finite grids in the mathematical treatment of matrix pencils are not implemented.
- The solver uses integer arithmetic and a prime field with 65,537 elements. It obtains a candidate smaller space by trying small Gaussian rational lifts, then requires an exact characteristic-zero witness. Failed lifting gives no exclusion.
- The independent verifier constructs the Pauli restrictions from partial traces, multiplies ordinary polynomials, eliminates in the opposite order and checks the exact witness. It uses the earlier verifier in `spaces/audit`. It imports no solver code.

Run `python3 -IB flags/checks/controls.py` for the physical inputs, exact ranks, altered records and invalid input checks. Run `python3 -IB flags/audit/pencils.py` for two abstract linear-algebra examples illustrating spurious roots and a multiple root. The latter file also checks the 128 basis words against all 211 operators including the identity. It is independent of the physical solver. Neither program solves the unrestricted existence question.
