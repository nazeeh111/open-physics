# A graph that fails on both sides of one ratio

The [forcing-a-zero data](https://github.com/bwesterb/ks/tree/34ff94dde6597f4b2288f9645b1aebdaa134c91b/robot-research/experiments/forcing-a-zero) contain 3,436 graph6 records and four additional graphs. **None of these 3,440 graphs has a representation by distinct real rays.** A representation here must satisfy every supplied edge. It may add any number of other perpendicularities.

There is a small trap when auditing these files. In 3,388 records at least one vertex can never be marked in a valid colouring of the stored graph. In the other 52 every vertex can be marked in some colouring. This distinction alone says nothing about representability or about the larger graphs from which obstructions may have been extracted. The [checker](tools/forced19.py) tests the stored graphs themselves. It reads the graph fields and discards the upstream geometric arguments.

* The first 3,436 fail the [squared-cosine interval test](GEOMETRY.md), with no subdivision. Isolated vertices pad smaller graphs to 20 for this test. Any representation extends over the padding.
* Three of the last four fail in [affine charts](cert/threecharts.jsonl). The [reader](tools/chart_check.py) uses exact polynomial arithmetic to verify their exclusions.
* The first of the four has a short rule of its own. The coordinate idea below uses the [upstream choice of axes](https://github.com/bwesterb/ks/blob/34ff94dde6597f4b2288f9645b1aebdaa134c91b/robot-research/experiments/forcing-a-zero/four-graphs/chart0.json). The sign argument needs no input chart or sum-of-squares certificate.

This verifies a list. For an argument that covers **all** smaller obstructions see [the independent 19-ray proof](NEVER.md).

## An 18-ray calculation

Use the original zero-based vertex numbers. Put rays 14 and 17 along the first and third axes. Since 15 and 16 are perpendicular to each other in the plane normal to 14, and both differ from 17, we may take

```math
 r_{16}=(0,t,1),\qquad r_{15}=(0,1,-t),\qquad t\ne0 .
```

Rays 0 and 3 are perpendicular to 17. Neither can lie on the second axis. If 0 does, the unique common perpendicular to 0 and 16 is 14, but must also be 1. If 3 does, the same conflict arises for 3 and 15 with common neighbour 4. Hence take

```math
 r_0=(1,a,0),\qquad r_3=(1,b,0).
```

Both parameters are nonzero because neither ray equals 14.

Write $[i,j]$ for the cross product of the representatives of rays $i,j$. Compute in order

```math
 \begin{aligned}
 r_1&=[0,16],& r_2&=[0,1],& r_4&=[3,15],& r_5&=[3,4],\\
 r_8&=[5,16],& r_{13}&=[2,5],& r_{10}&=[2,15].
 \end{aligned}
```

Ray 6 lies in the span of 5 and 16 because it is perpendicular to 8. It differs from 16, so its representative can be taken as $r_6=r_5+f r_{16}$ for a real number $f$. Now set

```math
 r_7=[8,6],\quad r_9=[10,7],\quad r_{12}=[6,13],\quad r_{11}=[12,13].
```

Every cross product here is required by two edges and is nonzero in any representation. No division by a parameter-dependent polynomial was needed.

One last edge requires

```math
 P=r_9\cdot r_{11}=Af^2+Bf+C=0 .
```

Put $D=4AC-B^2$. The identity $4AP=(2Af+B)^2+D$ makes a positive $D$ enough for a contradiction.

### The split

In the 717 terms of $D$, all coefficients are positive, the exponent of $t$ is even and the exponents of $a,b$ have the same parity. The constant is 4. So $D>0$ when $ab\ge0$.

When $ab<0$, write $a=-bt^2 x$ with $x>0$. The useful split is at $x=1$. The [small verifier](tools/corner.py) constructs the quadratic from the graph, expands it and performs the following two tests.

| Range | Substitution in $D$ | Positive terms | Constant |
|---|---|---:|---:|
| $x\ge1$ | $a=-bt^2(1+h)$ | 958 | 4 |
| $0<x\le1$ | $a=-bt^2/(1+h)$, multiply by $(1+h)^{12}$ | 1,498 | 4 |

In each row $h\ge0$, and every term is a positive multiple of a monomial in $h,b^2,t^2$. The factor used to clear the denominator is positive. These two coefficient checks prove the sign for **every real choice** of the parameters, including the shared boundary. Thus the edge $9,11$ is impossible.

To [repeat the check](CHECKS.md#check-forced19) put the two files from the pinned directory in scratch as `price19-upstream.gz` and `four-forced.txt`. Their upstream names are `price-19-20.jsonl.gz` and `four-graphs/graphs.txt`. Both file digests are checked.

~~~sh
c++ -O3 -std=c++17 tools/cosines.cpp -o scratch/cosines
python3 -B tools/forced19.py
~~~
