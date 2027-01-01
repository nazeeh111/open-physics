# Test every qutrit in a proposed space

All commands below use the Python 3.10+ standard library. Start in the directory with
`checks/` and `audit/`. In the source archive this is `anc/`. Give each saved input
a fresh filename. For a first run without writing anything, try

```sh
python3 -IB checks/examples.py bridge | python3 -IB checks/solve.py -
```

The four supplied columns span a complex space. Adding their spin reversals gives
eight dimensions. Only two qutrits there pass the 189 weight-two Pauli tests. One
already lies in the original span. Both fail `ZIIIIII`, so no qutrit in either space
passes all 210 tests.

## Get an independently checkable result

```sh
python3 -IB checks/examples.py bridge > bridge.json
python3 -IB checks/solve.py bridge.json --json > bridge-result.json
python3 -IB audit/verify.py bridge.json bridge-result.json
```

The last command recomputes the result with a separate implementation. It also
accepts the result on standard input. Keep the exact input bytes. Even a change in
white space changes the recorded SHA-256 digest. A successful verification means
the stated conclusion follows for that input, which may include an inconclusive
result. An invalid input or a failed verification exits with an error.

## Bring your own columns

Use either layout in a JSON object, with only the indicated key.

* `rows` holds 128 nonempty rows of the same length. Rows run from `0000000` to
  `1111111` in binary order. The leftmost Pauli letter acts on the leftmost bit.
* `columns` holds a nonempty list of dictionaries. Each dictionary maps seven-bit
  strings to amplitudes. Omitted entries are zero.

For example, the following gives three columns. The first has two nonzero entries.

```json
{"columns":[{"0000000":1,"1110000":["1/2","-1/3"]},{"0000001":1},{"0000010":1}]}
```

Use integers, quoted signed integers or fractions with positive denominators,
or `[real,imaginary]` pairs with these entries. Avoid decimal notation and exponents.
Duplicate keys and zero columns are errors. Dependent columns are fine. No
normalization is needed. The **span over all complex numbers** is tested. If
you round numerical columns to fractions, the conclusion is about the resulting
exact span. Use the quantitative bound below to say something about nearby spaces.

## Read a record

Let A be the original span and H the span of A and its spin reversal. Spin reversal
means complex conjugation followed by seven copies of the Pauli Y matrix.

| Field | Meaning |
| --- | --- |
| `spin_dimension` | Complex dimension of H, capped at `at_least_22` |
| `pairs` | All three-dimensional subspaces in H passing 189 weight-two tests |
| `full` | The subspaces still passing after all 21 single-site tests |
| `original` | The two counts restricted to A when a family was found in H |
| `nullity` | Dimension k of the kernel of the alternating forms, when computed |
| `chains` | For each pencil, `singular` or the dimensions at each step, the retained physical dimension and the dimension after intersection |
| `rank_lower` | A proved rank lower bound, which may suffice without computing k |

The main counts can be `none`, `two`, `circle` or `unknown`. The original span
can also select `one`. If H has no pair solutions, neither does A. The value
`unknown` never certifies absence. A certificate for H makes no assertion about
solutions elsewhere in the 128-dimensional physical space.

* The program decides every input with spin dimension at most six. For larger
  inputs it decides all cases with k at most ten. Then the spin dimension
  cannot exceed twenty by the row count.
* It uses the support of the kernel, up to three exact pencils when
  11 ≤ k ≤ 2 dim(H) − 3, and the one-covector procedure through k = 12.
  An unsuccessful reduction can give `open`. The paper also proves a decision
  through k = 12 by polynomial factorization. That step is outside the program.
  At spin dimension 22 or higher it returns `large` without solving.
* As a quick check, run `falling` in place of `bridge`. Both examples start
  with 12 → 8 → 7 → 6. For `falling` the dimensions keep dropping to zero.
  Reaching six once is insufficient. In `residual` just one bivector survives.
  Its spin-closed support has dimension four. Fewer than four surviving bivectors
  rule out all pair solutions regardless of their support.
  In `larger` the three trials are
  inconclusive. The `circle` example gives infinitely many pair solutions.

## Recover the candidate subspaces

For `reason` equal to `sphere`, read `frame` as three sparse columns X.
The lists `pair_axes` and `full_axes` give bases of real subspaces of
three-space. Take **all unit vectors** n in the relevant subspace. An empty
basis gives no point, one axis gives its two normalized signs, and two axes give
a great circle. A listed `original.point` uses the displayed sign after
normalization. The chart is

```text
(a,c) = (1 + n₃, n₁ + i n₂)      except at the south pole, where (a,c) = (0,1)
M     = a X + c ΘX
V     = M (M† M)^(−1/2)
```

Each n represents the column span of M. The positive inverse square root
orthonormalizes it. The weight-two scalar list `pair_means` omits zeros.
`failed_somewhere` lists individual single-site tests that fail on at least
one member of the pair family. Use `full_axes` to determine the simultaneous
solutions. Intermediate frames or means on a rejected record are only trials.

## How much would an exact code have to leave the space?

For spin dimension six, run

```sh
python3 -IB checks/examples.py tail > tail.json
python3 -IB checks/gap.py tail.json
python3 -IB checks/gap.py tail.json --json | python3 -IB audit/gap.py tail.json
```

`defect_lower` bounds from below the root sum of squared Frobenius norms of the
189 traceless compressions for every isometry into H. `miss_probability_lower`
bounds from below the probability outside H of any exact full code on the
maximally mixed logical input. A zero bound is inconclusive. The programs
respectively use a characteristic polynomial and symmetric elimination.

## Repeat the checks or resume one case

```sh
python3 -IB checks/controls.py
python3 -IB audit/identities.py
python3 -IB checks/controls.py falling
python3 -IB checks/controls.py gap-dense
```

The controls cover 16 subspace inputs, three quantitative tests, ten invalid
inputs and 50 changes to records or input bytes. Use `--help` to list the case
names. Each case is deterministic and can be run independently. The identity
checks include all seven-qubit Pauli multipliers, synthetic complex frames,
the six-dimensional example's spectrum and all 495 maximal minors in Section 7.
