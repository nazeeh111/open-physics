# Choosing polynomial factors with hidden root locations

How much does knowing the root locations help? The [paper](hidden.pdf) considers a monic polynomial of degree $kq$ with at most three labeled root types. You know how many copies there are of each type. You can ask which of two divisions of the same roots between two rows has smaller product of uniform norms. The output is a division among all $k$ rows, each with $q$ copies. The norm interval is $[-1,1]$.

The [implementation](software/hidden.py) requires only Python 3.12 and its standard library. It accepts exact signs from a callback. It also offers three ways to use no signs. To reproduce the worked example, run these commands here, or in the source archive's `anc/` directory.

~~~sh
python3 -BSO software/example.py
python3 -BSO software/tests.py
~~~

The first program uses a family where the true minimum is one. At $q=2^{4096}$ it finds the exact allocation in 8,196 signs. Allowing a factor $\exp(hD/32)$ above the minimum takes 31 signs on that input. The second program independently checks the small optimizations, table constraints, five-sign threshold and other stopping rules. All counts here are classical comparisons. The precision needed to provide each answer is outside the model.

## Choose a tolerance

For table $T$, divide the product of its row norms by the full polynomial norm to obtain $K(T)$. Let $K_*$ be the minimum for the same input. An additive tolerance $\delta$ means

$$
   \log K(T)-\log K_*\le\delta .
$$

All logs are natural. The program takes `beta`, a nonnegative integer or `fractions.Fraction` giving $\delta/(hD)$, where

$$
 h=\lfloor k^2/4\rfloor/k,\qquad
 D=\log(2q)+1+t,\qquad t=\exp(-1-t)\simeq0.27846.
$$

| `beta` | Worst number of signs as $q$ grows | What it means |
|---|---|---|
| 0 | Order $\log q$ | Exact optimal allocation |
| A fixed number strictly between 0 and 1 | Order $\log\log q$ | A specified multiplicative loss is allowed |
| 1 | At most five if $\log q\ge64$ | Gap at most $hD$ |
| Above 1 | Bounded | Same five-sign guarantee for large $q$ |

The exact dependence on a tolerance that changes with $k,q$ is Theorem 1.1. Five is an upper bound. Its degree condition is extremely large. No universal minimum number of signs at that threshold is claimed. A sufficiently large tolerance permits zero queries.

### An exact callback

Start a Python session in `software/` or run `python3 -BSO -` there with the following code. The example has roots $1/11,-1/2,-1/3$. On each half-interval every individual distance is largest at the outer endpoint. Thus testing both endpoints gives the true continuous maximum for each row, including the full product.

~~~python
from fractions import Fraction
from math import prod
from hidden import allocate

roots = (Fraction(1, 11), Fraction(-1, 2), Fraction(-1, 3))
counts = (10, 1, 1)

def peak(row):
    return max(prod(abs(x-z)**n for z, n in zip(roots, row, strict=True))
               for x in (-1, 1))

def compare(a, b, c, d):
    difference = peak(a) * peak(b) - peak(c) * peak(d)
    return (difference > 0) - (difference < 0)

answer = allocate(2, 6, counts, compare)
print(answer.table)
print(prod(peak(u)**n for u, n in answer.table) / peak(counts))
~~~

Expected output

~~~text
(((5, 0, 1), 1), ((5, 1, 0), 1))
3125/2592
~~~

### Input contract

`allocate(k, q, counts, compare, beta=0, bounds=None)` returns `Run(table, calls, stop)`.

- `k` and `q` are integers, $k\ge2$, $q\ge1$. `counts` is a triple of nonnegative integers summing to $kq$. Combine identical squared distance factors in a single column. A missing site can be padded with count zero. At most two genuine root types can be used if the last column represents unused degree with factor one.
- `bounds` optionally gives three pairs of inclusive integer lower and upper count limits in $[0,q]$. These bounds apply separately to every row. They must contain each column mean. For example, to restrict a single copy of the last site per row, use `((0,q), (0,q), (0,1))`. Every queried row obeys these bounds.
- `compare(a,b,c,d)` receives four rows of counts with $a+b=c+d$. It returns the integer $-1,0,1$ according as $\|P_a\|\|P_b\|$ is less than, equal to or greater than $\|P_c\|\|P_d\|$. It must return exact signs consistently, including ties. The signs may concern hypothetical rows absent from the output. The callback can drop any linear function of the counts from its log costs since such terms cancel.
- `table` is a tuple of at most three pairs `(row, repetitions)` in lexicographic order. The entries of each row use the input column order. `calls` counts signs used, including repeated queries. `stop` records why the search ended. `face`, `equal rows` and `support` imply optimality. The remaining reasons, `width`, `dyadic`, `geometric`, `short strips` and `three flips`, guarantee the requested tolerance.
- The endpoint shortcut above does not work for arbitrary complex sites. A sign based on a sampled norm or rounded value can be incorrect. The program validates input formats and the geometry of the queries but cannot certify the caller's signs.

## Use multiplicities alone

`blind(k, q, counts, criterion="worst")` uses no comparisons and has no extra count bounds. All nonempty columns represent genuine roots. Its output lists `(probability, table)` pairs with exact rational weights. There are at most two tables in the distribution and four distinct rows per table.

| Criterion | Guarantee studied in Theorem 1.2 |
|---|---|
| `"worst"` | Deterministic bound for every placement |
| `"half"` | Probability at least one half of attaining the smaller bound $h\log(2q)+O(k)$ |
| `"expected"` | Worst expected excess in the logarithm |

These guarantees have additive $O(k)$ remainders. The program does not compute exact finite-degree minimax regret. For example, at three slots, averaging over overlaps optimizes a different objective from asking for a fixed success probability above one half. At that width the expected-loss rule uses the integer parts of the counts as well as their residues. The manuscript explains the rational approximation to this adjustment.

## Verification

All programs fail on violated checks even under `python3 -O`. The following extra checks run independently of the sign search implementation.

~~~sh
python3 -BSO software/contacts.py
python3 -BSO software/five_check.py
python3 -BSO software/grid.py
python3 -BSO software/placements.py
python3 -BSO software/walk.py
~~~

- [Tests of the public routines](software/tests.py) reproduce the four costs in Figure 1, enclose the exponential cutoff with a rational Taylor bound, reject malformed queries and inputs, and compare 640 small exact answers with dynamic programming. The latter uses endpoint maxima on a vertical strip, including some dummy columns. Tests with binary counts include 90 checks using all six column orders, 1,000 large-degree instances at `beta=1`, 10 examples using consecutive Fibonacci numbers, 3,750 laws with no comparisons and four further three-slot corrections.
- [Endpoint contacts](software/contacts.py) enclose $t$ with rational bounds on logarithms. They verify that the elementary split can exceed the tolerance $hD$ at seven degrees through $q=12\cdot 2^{64}$. For each row, the only candidate beyond the endpoints is a stationary point in a gap. Monotonicity of the log derivative permits certified bisection there. The reported interval bounds the difference between the starting and comparison tables after subtracting $hD$ and dividing by the positive scale $\tau$ of Section 3. It gives a lower bound on the corresponding excess over the global optimum.
- [Five-sign estimates](software/five_check.py) verify short projected histories, including 572 at the end of the first strip and 4,004 after leaving it. There are also 342 tests of the ordering of supporting slopes. These histories concern the geometry of flips. Some may not arise from row norms.
- [Overlap calculations](software/grid.py) verify 89,723 pairs of residues through width 100, further large cases, parity reduction for 55,696 pairs of arbitrary signed lists and 54,660 comparisons with affine positive parts.
- [Moving placements](software/placements.py) check 400 comparisons with large real inventories and use dynamic programming to find exact optima for 144 examples with moving complex roots. There are 288 binary tables in the latter comparisons. The check uses endpoint distance bounds valid for every competing row of these instances.
- [Triangle calculations](software/walk.py) visit 7,892 merged strips with 24,245 pieces and test 54,314 stopping inequalities. The unbatched walk checks the supporting inequalities on 37,756 lattice points. Further tests include 174 dynamic-programming comparisons and 280 couplings. This program implements the geometry separately from `hidden.py`.

These numerical checks exercise examples. The asymptotic conclusions use the proofs.

## Lean coverage

[Blind.lean](lean/Blind.lean) treats the deterministic integer optimization and related conditional inequalities. The development uses Lean 4.19.0 with [mathlib c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). With these dependencies on the import path, run

~~~sh
lean -j 1 lean/Blind.lean > lean/Blind.log 2>&1
python3 -BSO lean/check.py
~~~

Require the first command to succeed before accepting the compiler transcript. The [audit](lean/check.py) matches all 126 printed theorem dependency lists with the source. It allows only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, checks for prohibited declarations and exercises the finite formulas on integer data.

Theorems `sharp_E` and `sharp_Z` give the exact deterministic budgets. `simultaneous` and `physical_table` give the joint construction and actual count table. `E_equal`, `sharp_gap` and `first_gap` give the exceptional cases and gaps. Other theorems handle signed tests, the half-probability obstruction and implications of given probe inequalities. Lean does not prove the analytic probe hypotheses, the general search algorithm, expected regret, the full minimax statements about complex polynomials or any quantum lower bound.

## Typesetting

Run pdfLaTeX three times on `hidden.tex` at the top level of the source bundle. In a repository checkout, `python3 -BSO build.py --match` also reconstructs the source archive and checks that the resulting PDF matches the checked-in copy under the matching TeX installation.
