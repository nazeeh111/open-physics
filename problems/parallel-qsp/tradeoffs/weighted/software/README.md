# Weighted extremizers for a repeated root

This package searches for the number of distinct exceptional roots that makes a polynomial hard to split. It gives both a polynomial with rational roots and enclosures of the exact extremizer. It uses Python 3.11 or later with its standard library.

At **64 packets of degree 512** the weighted family with at most 32 exceptions is hardest with **30 exceptional roots**. A certified rational witness has amplitude cost greater than **539.706 times the worst two-site optimum**, even allowing arbitrary two-site locations and multiplicities. The comparison concerns exact separate-factor normalization on an interval. It gives no general lower bound on quantum measurements.

## Reproduce the results

Run from this directory.

```sh
python3 -BSO check.py records/d64q512.json --roots 30
python3 -BSO check.py records/d20q911.json --all --cap 9
python3 -BSO study.py --match | diff -u expected.txt -
python3 -BSO explicit_check.py | diff -u explicit.txt -
```

The first command checks every count and prints enclosures of the true roots and contact points for the chosen count. It also prints an exact rational product with one common root and the listed exceptional roots. The second lists every threshold and uses only the first nine weighted counts in the maximization. The two-site reference always uses all counts through floor(d/2). The third regenerates each record and verifies it. Omit `--match` to skip regenerating the bundled records. The fourth tests an independent Jacobi construction.

To start or resume a search, supply an unused output file. Each completed row in the optional checkpoint directory is checked before reuse. A failed check stops without overwriting that row.

```sh
out=$(mktemp -d)
python3 -BSO find.py 24 512 "$out/result.json" --checkpoints "$out/rows"
python3 -BSO check.py "$out/result.json" --roots 11
python3 -BSO explicit.py 24 512
```

The implementation accepts integer widths from 2 to 128, local degree at least 512 and total degree at most 2⁴². These are software limits. A search that fails to produce a valid record issues an error. The verifier reports an error if the requested winning comparison cannot be separated. The bundled tests were run on Python 3.12.16.

## Reading the results

For width d and local degree q, put n = dq. Each candidate has N = n−r copies of one real root b and r simple exceptional roots. B = b/(1−b) is greater than one. The weighted score is B raised to the power q(d−r), using the optimal B for that count. The two-site reference uses one repeated exceptional root. Every row in the following table is independently enclosed by the integer checker. Ratios are rounded downward. Each ratio already holds for the rational witness.

| d | q | Best weighted r | Best two-site r | Weighted / two-site |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1,024 | 4 | 4 | > 1.885 |
| 20 | 910 | 9 | 9 | > 5.727 |
| 20 | 911 | 10 | 9 | > 5.727 |
| 20 | 2,335 | 10 | 9 | > 5.998 |
| 20 | 2,336 | 10 | 10 | > 5.998 |
| 24 | 512 | 11 | 11 | > 8.705 |
| 32 | 34,359,738,368 | 16 | 16 | > 20.613 |
| 64 | 512 | 30 | 30 | > 539.706 |

At width 20 the winning weighted count changes between 910 and 911. The winning two-site count changes between 2,335 and 2,336. The table makes no assumption about the omitted degrees. The largest input represents 2⁴⁰ roots.

In [expected.txt](expected.txt), an interval of the form `[a,b]eK` means that both integer endpoints are multiplied by 10 to the power K. The ratio column is a lower bound in millionths. Each margin is a lower bound in billionths on the winning score divided by its strongest rival, minus one. The certifier uses exact integers internally. Both amplitude scores at every count have relative interval width at most 2⁻⁶⁰.

## What is certified

Use [0,1] as the input interval. To work on [−1,1], compose every factor with (1+x)/2. To obtain the globally nonnegative response, square the resulting real polynomial. The printed factorization scores apply to amplitudes.

For each rational witness the common factor is

$$
z_B(x)=(1+B)x-B.
$$

If the listed exceptional roots are v₁,…,vᵣ, the full product is

$$
P(x)=z_B(x)^N\prod_{i=1}^r\frac{x-v_i}{1-v_i}.
$$

The norm of P is one. Give each exceptional root a separate packet with q−1 copies of the common root. The mixed packets have norm one and each pure packet has norm Bᵠ. Every alternative partition has at least d−r pure packets, and all remaining normalized factors take value one at one. This proves optimality of the assignment on the rational input. For the exact weighted optimizer the checker encloses the same quantities.

The solver covers the oriented class of Theorem 1.1 with an exception cap at most floor(d/2). It does not search the additional counts above this cap in the second range of the theorem. Its weighted scores provide lower bounds on the unrestricted problem. The earlier two-end construction in [A weighted potential game for many balanced polynomial factors](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/tradeoffs/game/game.pdf) gives a stronger unrestricted lower base in the joint limit.

## Why the checker works

[find.py](find.py) uses floating-point seeds, decimal interpolation, Newton steps and bisection. [check.py](check.py) imports none of that code. It checks only exact integer inequalities and rational intervals.

The grid constants in version `weighted-1` are G = 2¹²⁸ and C = 2¹¹². Each record lists rows in count order. In each row, `roots` and `peaks` are integers representing t = Nx/b in units of 1/G. The first contact at zero is implicit. A stored scalar k for `B` or `Z` means the bracket [(k−1)/C, (k+2)/C]. All nonnegative powers are bounded by repeated squaring with directed rounding at denominator 2³⁸⁴.

* **Continuous maxima.** For the monic trial polynomial F in t, multiply by the weight w(t) = (1−t/N)ᴺ. The logarithmic derivative of w|F| decreases strictly between consecutive roots and on the final interval. The verifier brackets each positive critical point within three grid steps. The product of individual upper bounds on that bracket gives a ceiling H. The left endpoints and zero supply alternating values of magnitude at least h.
* **Optimal threshold.** At A = N(1+1/B), divide by F(A) to normalize. The weighted minimax value lies between Bᴺ h/F(A) and Bᴺ H/F(A). A strictly better competitor than the lower bound would force r sign changes in the difference and a further zero at A. The verifier tests these inequalities on opposite sides of one.
* **Actual roots.** At the alternating witnesses tⱼ, the interpolation weights are the reciprocals of w(tⱼ) times the product of distances to the other witnesses. Monicity fixes the signed weighted sum. The total weighted difference from the monic optimizer is bounded by 2(H/h−1). Lagrange interpolation therefore bounds the pointwise difference by this number times the largest product of distances to all but one witness. The checker proves identical signs at both ends of intervals of radius 2⁻⁸⁰ around each trial root in t. Moving the derivative brackets by the same radius encloses the exact contact points.
* **Two sites.** Z is the reciprocal of z in [the two-site formula, Sections 2–4](https://github.com/nazeeh111/open-physics/blob/71a484ad12f164005688b11e9f3ca9b0c0d71405/problems/parallel-qsp/tradeoffs/twosites/twosites.pdf). The verifier brackets its monotone scalar equation and evaluates Z raised to q r(d−r). The reduction from all multiplicities to the tested range uses the cited theorem.

The tests cover 104 count rows, 972 individually enclosed exceptional roots, 240 direct rational residual comparisons, an independent one-root calculation using unrounded integer powers, and 15 deliberately altered records.

## An explicit alternative

[explicit.py](explicit.py) uses just one positive scalar equation. For each r it brackets the solution of

$$
169B^{2n}=100r\left(\sum_{k=0}^r
 \binom{2n-r}{k}\binom rk(1+B)^k\right)^2.
$$

Put m = r−1 and let Jₘ be the degree-m shifted Jacobi polynomial with weight (1−u)²ᴺ. Use the exceptional polynomial H(u) = u(1−u)Jₘ′(u) − NuJₘ(u). At the printed lower B the normalized product is z_B(x)ᴺ H(x/b)/H(1/b). It has norm one. The score obtained from the scalar equation is within a factor three of the best weighted score by the accompanying analytic bound. This program only needs a safe lower bound on the product of the packet norms. The table in [explicit.txt](explicit.txt) bounds the weighted score divided by the attained lower bound in millionths. The largest ratio in these tests is below 1.463. The script also checks 24 Jacobi differential equations and norm integrals by exact polynomial arithmetic.

The weighted Jacobi matrix-coefficient estimate is classical. See [Haagerup and Schlichtkrull, equation (20)](https://arxiv.org/abs/1201.0495). The derivative construction and its comparison with the weighted minimum are explained in the accompanying manuscript.

## Additional checks

Run `python3 -BSO verify_factor.py` and compare the output with
`verify_factor.txt`. This checks 80 Jacobi raising identities and variances
by exact beta integrals, 235 conformal identities and 96 comparisons of
weighted count rows with the new three-site bound.

Run `python3 -BSO three_site_check.py` and compare the output with
`three_site.txt`. The script uses decimal seeds for 17 small cases.
It checks every two-site count by exact powers and certifies each proposed
three-site polynomial and packet norm by rational critical-point brackets.
The final column is a lower bound in millionths on the achieved amplitude
cost divided by the optimized two-site worst price. These comparisons use
packet sizes from 2 through 10, independently of the search program's
minimum packet size of 512.
