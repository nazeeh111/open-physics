# Exact comparison on 60 small root lists

The benchmark contains twenty instances at each of `(k,q) = (2,4), (3,3), (4,2)`. Each list has kq distinct root entries. For a split into k packets of q entries, K denotes the product of the separate uniform norms on [−1,1] divided by the norm of the full polynomial. Each column below counts inputs on which the method attains the minimum. The final column encloses the worst ratio of amplitude costs, before squaring.

| Method | (2,4) | (3,3) | (4,2) | Total | Largest K/minimum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Default | 11 | 8 | 1 | 20 | [3.439777, 3.439778] |
| Coordinate cycle | 11 | 10 | 1 | 22 | [1.846303, 1.846304] |
| Polished search | 20 | 18 | 20 | 58 | [1.064164, 1.064165] |
| Input cycle | 11 | 7 | 2 | 20 | [3.376704, 3.376705] |
| Reverse load | 18 | 17 | 20 | 55 | [1.247112, 1.247113] |

There are 44 unit optima, and 52 of the inputs have multiple optimal partitions up to packet labels. All twenty default successes are tied unit optima. The default beats the coordinate cycle on 6 inputs, ties on 22 and loses on 32. It ties the polished result on 20 inputs and loses on 40. Only two of these twenty cost ties use the identical partition. The polish records themselves certify 44 of their 58 optima.

## Scope

All real parts lie in [−1/3,1/3]. Hence every root is regular. Since q is at most four, neither sign has the five full rows needed to start the regular block assignment. Every entry goes to the final fill, which sorts the decay coefficients β and places each root in the least loaded packet with space. The two sorted lists of nonregular entries are empty throughout. This benchmark cannot measure the benefit of their alignment. The four comparison modes in `algorithm/endpoint.py` all reduce to the input cycle here.

Input order breaks ties between equal decay coefficients. The program tries all 75 orders across the 60 inputs, permuting entries only within equal-β classes and restoring their original indices before comparison. Six costs vary. Eighteen inputs are optimal for every order and 21 for at least one. In case 39 the two roots 19/60 and −19/60 have the same β. Exchanging their positions changes the default from the worst observed ratio to an optimal unit split.

Even distinct β values can give a large ratio. At each width k and q in {2,3,4}, the supremum of K/minimum over this strip for the default is

$$
2^{\min\{q\lfloor k/2\rfloor,\ k\lfloor q/2\rfloor\}}.
$$

To see this, give each occurrence the base-two logarithm of its endpoint distance ratio, a number in [−1,1]. Every packet peaks at an endpoint. Let A be the union of the default packets with positive log totals. The log ratio to a competing split equals the sum of the votes on A minus the sum of the positive parts of the competing packet totals. For a competing packet meeting A in c entries this difference contributes at most min(c,q−c). Adding gives both bounds in the exponent, since the size of A is a multiple of q.

Start with distinct positive roots just below 1/3 and negate all entries in half the default packets, rounding the number of packets down. Signs do not affect this particular fill. The votes on the chosen packets approach one and the others approach minus one. Spreading the positive votes as evenly as possible among the competing packets attains the exponent in the limit. The checker also compares these assignments at k = 2 through 12 on 33 equal-magnitude lists and 33 lists of distinct roots. The exact ratios attain the bound on the first 33 and exceed 99.9% of it on the other 33.

The same proof handles k ≤ n < 5k and a narrower strip of half-width r between zero and 1/3. Write M for the sum of the largest floor(k/2) packet sizes and T for the sum of the half-sizes rounded down separately. The supremum is ((1+r)/(1−r)) raised to min(M,T). For the construction choose floor(k/2) packets of combined size min(M, floor(n/2)). Such a subset exists because the sizes differ by at most one. Spread the selected votes up to the half-sizes rounded down first, then put any excess one per odd packet.

## Replay

Use Python 3.11 or later with the standard library. Place this directory beside `algorithm/` and run from their parent.

```sh
python3 -BSO small/compare.py --match
python3 -BSO small/compare.py
python3 -BSO small/compare.py --rows
python3 -BSO small/compare.py --case 39
```

The first command regenerates [the summary](summary.txt) and [every exact comparison](cases.txt). The next two print these files. The last prints an individual input as JSON for `algorithm/endpoint.py`. The program imports the actual default and all four alternatives, replays the default's continuous norm checker and checks its amplitude enclosure against the exact rational square on each input. A separate calculation reconstructs the default fill for each order, without the heap.

The [baseline table](baselines.txt) stores each input in the original order and the earlier coordinate and polished partitions. The field `x60:h70` lists integer pairs A:B. The real part is A/60 and the **squared** imaginary height is B/70. The field `flagged` reports the earlier checker's optimality verdict, tested here against the exact minimum. No reported cost is used as a search bound.

In [cases.txt](cases.txt) an assignment is a word giving one packet number per input site. The packet numbers start at 1 in order of first appearance. The case numbers start at 0. The program enumerates these words with each packet number used q times and checks the count against (kq)!/(k!(q!)ᵏ). This gives 35, 280 and 105 partitions per input of the three respective sizes, or 8,400 in all. The field `optima` counts all minimizers. The field `example` gives the lexicographically first. The two `order_K2` columns give extrema over β tie orders. All cost columns in this file are exact rational **squared** costs. Amplitude ratios in the summary use integer square roots to enclose the answer in millionths.

For the endpoint calculation write Q(x) = (x−a)²+h and w = (1−x)/2. Then

$$
Q(-1)Q(1)-Q(x)\{wQ(1)+(1-w)Q(-1)\}
=(1-x^2)(1+h-3a^2+2ax)\ge0.
$$

The harmonic mean bound implies the weighted geometric mean bound, which multiplies over any subset. Thus the maximum of each product is an endpoint value. The squared endpoint distances have numerators 7(60±A)²+360B over a common denominator of 25200. This denominator cancels in K². Integer comparisons decide all optima and ties.

## Earlier methods and optional regeneration

The [earlier study](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/POLISH.md#exact-small-optima-and-failure-cases) uses seed 19043 and a 32-bit search in [polish_tests.py](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/polish_tests.py). The coordinate cycle deals roots in increasing order of real part. The polished search refines this starting assignment. The additional [reverse-load rule](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/strip/software/strip_solve.py) reflects the endpoints when needed to orient the full product, sorts the signed squared distance ratios in decreasing order and matches successive blocks to increasing accumulated packet ratios. It is optimal here at q = 2.

To repeat the original search as well, use a checkout with `tradeoffs/factor` and its sibling dependencies. Give the location of that factor directory as the argument.

```sh
python3 -BSO small/source.py /path/to/tradeoffs/factor --match
```

This optional command regenerates all sixty inputs, asks both earlier routines for their allocations and runs the earlier continuous checker. The standalone comparison reads the stored inputs, avoiding any dependence on the Python sampling implementation.
