# One packet that absorbs a share of the loss

The solver builds k balanced factors on [0,1] from rational complex roots with integer multiplicities. Each linear factor is divided by its larger endpoint modulus. Write L for minus the logarithm of the normalized full sup norm and K for the product of packet sup norms divided by that full norm. The certificate proves

$$
\log K\le(1-\alpha)L,\qquad
\alpha=\frac{q-a}{n-a},\qquad q=\lfloor n/k\rfloor,
$$

when the first packet can hold the reserve. Here n counts all root occurrences and a counts the reserved ones. The guarantee concerns this specific allocation. The optimal allocation may be better.

## Replay

Python 3.11 or later with its standard library suffices. Run here.

```sh
python3 -BSO study.py | diff -u expected.txt -
```

This rebuilds both allocations and compares them with the stored traces. It also checks their continuous norms separately and exercises nine negative controls and three zero-loss boundary cases. For the solver and independent reader separately, use a fresh output path.

```sh
out=$(mktemp -d)
python3 -BSO solve.py mixed.json "$out/proof.json"
python3 -BSO verify.py mixed.json "$out/proof.json"
python3 -BSO verify.py binary.json binary.proof.json
```

The examples use binary-sized counts. No loop expands the multiplicities. All bounds and comparisons are exact rational operations.

| Input | n | k | q | a | Powers retained initially | Moves retaining a positive power | Certified upper on log K | Direct check of log K |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Mixed](mixed.json) | 773 | 3 | 257 | 114 | 20 | 11 | 0.442704 | [0.377825906126, 0.377825906127] |
| [Binary](binary.json) | 123,145,302,310,933 | 7 | 17,592,186,044,419 | 114 | 107 | 8 | 0.348215 | [0.348214285714, 0.348214285715] |

The mixed case has unequal packet sizes. It makes six moves preserving both the first and second powers, five preserving the first power and three preserving cardinality alone. In the binary case the first packet has degree above 17 trillion. The complete trace and allocation take less than 4 KiB. Neither case tests the cost of finding roots from coefficients.

## Input and certificate

The input keys are `k`, `B`, `sites` and `witness`. Each site is [real part, imaginary part, multiplicity] with integer coordinates or rational strings. The witness is a rational point of [0,1]. A root ξ in the original [−1,1] problem is represented in these coordinates by z = (1+ξ)/2, with its imaginary part divided by two as well. The integer B is a reserve parameter.

[solve.py](solve.py) needs no norm oracle. [verify.py](verify.py) checks a sufficient loss bound at the supplied witness. If y is one minus the normalized squared distance to a site, the loss of that site is −log(1−y)/2, bounded above by y/(2(1−y)). The sum U of these upper bounds with multiplicities must be at most 2kB/7. This implies L ≤ kB log(4/3) since log(4/3) ≥ 2/7. A singular or inconclusive witness is rejected. The failure of this sufficient test leaves the true loss open. Increasing B can weaken the bound. The solver uses the trivial guarantee log K ≤ L if q ≤ 8B+168.

For the optional `first_range_certified` flag the reader obtains a lower bound Z₀ on the sum of (1+|2z−1|)⁻² by rounding each radius up to an integer. It then tests U ≤ 2Z₀/(2k+Z₀), sufficient for L ≤ log(1+Z/k). The bound on the chosen allocation itself needs only the reserve condition.

The matrix `rows` contains integer packet counts in the original site order. Its column sums verify the product identity, including repetitions. The first row has q entries, and the other rows are filled cyclically to balanced sizes. Common scalar factors cancel in the ratio.

### Reserve and moments

* The solver looks for normalized distances below 1/2 in each of eight cells, taking up to B occurrences. At a repeated site the union keeps the largest count across cells. The reader accepts a cell as covered when B reserved occurrences have normalized distance at most 3/4 at each endpoint. Convexity gives the same bound throughout. Otherwise it checks the exact quadratic minimum for every remaining site.
* For each remaining occurrence write y(x) = a₀(1−x)+a₁x+c x(1−x). All coefficients are nonnegative. The guard G is the union of the largest 56 occurrences for each coefficient. The verifier checks the three resulting dominance inequalities. Thus the guard contributes at least 28M(x) in log loss, where M is the largest y among unreserved sites.
* For each residual multiplicity m, put floor(αm) occurrences directly into packet one and round only the fractional part. Start at the least positive d with q(3/4)ᵈ ≤ 1. At order t preserve the total count and the coefficients of every polynomial yʲ through j = t. Reduce to at most (t+1)² fractional entries and then release order t. At order zero only cardinality is required.
* A move stores [order, common denominator, numerator vector]. The last two fields use hexadecimal integer strings. Integral entries stay fixed. The solver eliminates integer columns. The checker instead tests each changed polynomial sum at 2j+1 distinct rational points for power j. Since its degree is at most 2j, these equalities prove the identity everywhere. The checker permits any valid trace satisfying these constraints, including combined moves that still preserve all required moments. The separate regeneration checks the exact solver output.

For each released power t, let Dₜ be the total downward movement from the fractional state at release to the final zero-one vector. Only the remaining fractional entries can change. On the uncovered cells all remaining y lie in [0,3/4], so the lost contribution of this power is at most

$$
M(x)D_t(3/4)^{t-1}/(2t).
$$

The verifier sums these bounds and adds the discarded tail 2q(3/4)ᵈ M(x)/(d+1). Its `error_units_up_millionths` is the resulting coefficient of M, rounded upward in millionths. The reported `changed_counts` sums the number of entries that changed after each order was released, counting one site once per affected order. The coefficient is checked against 14 and the available guard 28(1−α). Thus the first packet absorbs at least αL pointwise on every uncovered cell. Covered cells already give L/k. The other packets have normalized norms at most one. These facts prove the cost inequality without sampling a maximum.

### Independent checks of actual norms

In both examples one marker at zero belongs to the first packet. The background roots have real part between 1/2 and 3/4, so the unmarked packets peak at zero. On [1/2,1] all constituent moduli are at most their values at one. On [0,1/2] the marker limits the normalized full and first products to 1/2, while the verified endpoint loss at one is less than 2/3 < log 2. Consequently those two products peak at one. [study.py](study.py) computes the actual log cost by summing the losses at one outside the first packet. Six exact series terms and a geometric tail give the outward bounds in [expected.txt](expected.txt). This last check relies on the special geometry of the examples.
