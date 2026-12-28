# Combining the signed coefficients of short words

For arbitrary finite local dimensions and also for commuting player
algebras the winning probability is strictly below
**0.57488966429732551**. The [record](../../checks/interval-short.json)
gives a gap to the cubic strategy strictly between
0.00007450809169504211 and 0.00007450809169504212. The three-cycle
strategy might attain the true value. The proof leaves this open.

## Checking the last arithmetic

Start in this directory. Use Python 3.10 or later with assertions enabled.
Only the standard library is needed here.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB test_short.py -v
```

The tests check both trial levels, all four strict residuals, the upward
rounding of the two rows, the cubic bracket, the sign of both insertions
and several rejection cases. One test increases a single coefficient
enough to reverse a corner inequality. These tests read the tables.
The next calculation produces them.

## Recomputing the coefficients

For a full verification run the [large shifted-square
calculation](../expanded/README.md#reproduction), the [accepted-input
checks](../increments/README.md#replay) and the [projected-square
checks](../retained/README.md#recompute-the-coefficients) first. They
verify the old signed list, positivity and elimination, and the two
affine lists on which this calculation builds. To check the new step,
run the following from this directory.

```sh
python3 -IBu check.py
```

This may take some time. It recomputes the short part of the earlier
comparison and the projected-square correction, then verifies the
additional equations twice. It takes the earlier full multiplication,
the six large positivity checks and the absolute class totals for the full
list as inputs. Both methods use the same Pauli word rules, rotation
derivatives and earlier coefficients. No solver or numerical tolerance
enters the verification.

For an exact comparison with the committed record, including its
20 threshold examples, use this invocation.

```sh
python3 -IBu check.py --json \
  --threshold 0.57481 --threshold 0.574815 --threshold 0.57485 \
  --threshold 0.5748896 --threshold 0.57488966429 \
  --threshold 0.57488966429732550 --threshold 0.57488966429732551 \
  --threshold 0.5748896643 --threshold 0.57488966817 \
  --threshold 0.57488966817958473 --threshold 0.57488966818 \
  --threshold 0.57488967 --threshold 0.57488973659 \
  --threshold 0.574889736596 --threshold 0.574889736597 \
  --threshold 0.5748897366 --threshold 0.5748897383 \
  --threshold 0.57488973830424 --threshold 0.57489 --threshold 0.575 \
  | cmp - ../../checks/interval-short.json
```

## Reading the proof

Suppose a moment $m$ of size at most $a$ occurs with coefficient 3
on the right and 2 on the left of an inequality. Subtracting first
leaves $m$ and costs at most $a$. Treating the two numbers separately
can cost $5a$. This is the reason for recovering earlier signs.

1. [The input reader](sources.py) extracts all 6,335 labels of length
   at most four from the [original inputs](../expanded/README.md).
   Length counts player letters, with no extra letter for the referee.
   Rotations of a reduced label change axes but preserve support,
   questions and length. Each pivot therefore eliminates within a
   single length. Preserving the order of the labels gives the same
   result on these rows as full elimination. After 1,355 pivots, the
   two bare diagonal coefficients and 4,978 other coefficients remain.
2. [The additional data](adjustments.json.gz) contain a strict bound
   `cut`, a positive tangent parameter `h` and `eq`, a list of
   pairs of an equation and a signed integer. Use the multiplier divided
   by $10^{12}$ in the [earlier conventions](../increments/README.md#input-and-sign-conventions).
   The list contains 671 one-sided trials, 17 differences of orientations,
   89 stationarity equations and 1,302 differentiated rotation equations.
   Use the variable $z$ for the one-sided trials. They vanish at the
   actual limiting value $z=4\omega_{\rm c}$.
3. [The main program](check.py) collects these contributions and the
   [retained squares](../retained/check.py). It moves them to the right,
   combines them with all short signed terms and computes the affine
   coefficients at scale $81\cdot10^{60}$. There are 6,276 nonzero
   constants and 548 nonzero slopes. [The second method](second.py)
   expands the additional terms directly at each endpoint. In the
   reversed trial it inserts the projector on the left without reversing
   the word. The program compares every resulting coefficient exactly.
4. Remove the absolute charges of the 4,978 terms from the five earlier
   totals. Add the remaining charges back at the new scale after the
   short coefficients have been combined. The two bare diagonal
   coefficients have kept their signs.

In each row of `tables` divide the seven `integers` by the row's
`scale`. Call the results $d_0,d_1,r_{00},r_{01},r_{03},r_{11},r_{12}$
in that order. The labels here are pairs of question numbers, with
questions numbered $0,1,2,3$ for $00,01,10,11$. With
$h=1081529/10^6$ and $b=1/2-a$, evaluate

$$
(d_0+r_{00})a+(d_1+r_{11})b+
r_{01}(ha+b/h)/4+r_{03}a/4+r_{12}b/2-z.
$$

The true parameters must make this quantity nonnegative. It is
affine in $a$ and convex in $z$ because all the absolute values have
nonnegative multipliers. The four values for $a=7/32,1/4$ and
$z=4\cdot0.57488966429732551,2.2995589464$ are strictly negative.
The prior bound already excludes values above that rectangle.
