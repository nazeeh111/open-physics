# Exact tests for missing vectors

Use Python 3.10 or newer. All scripts use the standard library. From the paper directory, or from the extracted archive's `anc` directory, run

~~~sh
python3 -IB checks/span.py checks/example.json --verify --explain
~~~

This tests a proposed span **outside the code**. A missing vector is orthogonal to a hypothetical three-dimensional code, its spin reversal and all exact weight-two Pauli images of both. The test cannot certify an encoder.

### What to provide

Supply one JSON object with either of these keys.

* `columns` is a list of nonzero sparse generators. Each is an object whose keys are seven-bit strings. Omitted amplitudes are zero.
* `rows` is a dense matrix of 128 rows of equal positive length. Its columns are nonzero generators. Rows follow the strings from `0000000` through `1111111` in binary order.

Sites are numbered 0 through 6 from left to right. An entry is an integer, a quoted signed integer or fraction such as `"-2/3"`, or a pair `[real, imaginary]` of those numbers. Within a string the numerator can have a leading `+` or `-`. The optional denominator uses only decimal digits, beginning with 1 through 9. For example, `"1/01"` and `"1/+1"` are invalid. The Python interpreter's configured limit on decimal conversion applies to very long numbers. Neither program changes the limit. Use exact numbers. The programs reject floats, zero vectors, repeated object keys and malformed dimensions. Generators may be dependent. There is no normalization requirement.

### Read the result

* **excluded** means no nonzero member of this complex span can be a missing vector. With `all_pairs_singular` every pair has rank below four throughout. With `rank_one` the indicated triple separates from the other four sites. With `product_lines` all members have rank at most two on this cut and the rank-two members satisfy the product condition. The lines can change with the coefficients.
* **inconclusive** means neither the all-pairs condition nor any single cut covered the entire span. It does not establish membership. Individual vectors may still be excluded.

The first program tries an exact combination to discard tests that already fail there. It then calculates with polynomials for surviving tests. A zero pivot at a special combination never proves an identity. The verifier uses separate parsing, a real-coordinate dimension calculation, exterior products and the conic criterion on the opposite side of the cut. For large inputs the cost depends on the number of nonzero monomials. Sparse inputs and generators without unnecessary dependencies are usually cheapest.

### Save a portable certificate

Omit `--explain` for a small JSON record. It includes a SHA-256 digest of the exact input bytes. Keep that file unchanged. Each checker reconstructs the arithmetic from the input. No raw amplitudes appear in the record.

~~~sh
python3 -IB checks/span.py checks/example.json > result.json
python3 -IB audit/span.py checks/example.json result.json
python3 -IB checks/span.py checks/example.json | python3 -IB audit/span.py checks/example.json -
~~~

The example has two independent generators. Their three-site column spaces have zero intersection. No common product line on that side suffices, yet the symbolic test covers every complex combination. The 23-dimensional example in `controls.py` fills a complete row and column of a three-versus-four matrix.

### Reproduce the mathematical checks

~~~sh
python3 -IB checks/ranks.py
python3 -IB checks/ranks.py --json | python3 -IB audit/ranks.py
python3 -IB audit/identities.py
python3 -IB checks/controls.py
~~~

The rank programs cover 285 specified states and certify 570 matrix ranks. Their record digest is `4bf84f916c61893a3d5c222f733a7323efa1ad3c1db92f49a887b3fd619057ca`. In this enumeration only, bit masks count sites within each block starting at the least significant bit. These masks are internal to the integer cases. The public span input uses the left-to-right order above.

The controls include a nonconsecutive cut, two moving product lines, a common quadratic root outside the Gaussian rationals, incompatible product directions, a misleading specialization, and two generators that are excluded separately though the test on their span is inconclusive. Add `--large` to include all 128 computational basis vectors. The controls check malformed inputs and deliberately altered results too.
