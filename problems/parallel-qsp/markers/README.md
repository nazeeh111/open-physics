# How many places on the interval need attention?

A polynomial may have many different roots concentrated near just a few places. The [sixth paper](../paper/windows.pdf) counts those places with a set of **markers**. One marker is a point that can serve several nearby test intervals. Fewer markers give a smaller correction in the upper bound on the cost of a split.

| Three degree-32 examples | Smallest number of markers |
| --- | ---: |
| [Power](power-16-2-0.json) | 1 |
| [Squared cosine approximation](cos-16-2-4.json) | 3 |
| [Squared Chebyshev polynomial](cheb-16-2-0.json) | 13 |

The [table](certified.csv) gives exact minima for all 34 inputs. These numbers measure root geometry. They do not identify a minimizing factorization.

## Definition

Choose the monic product $P$ of the upper-half-plane representatives and half the real multiplicities. Write $M=\max_{[-1,1]}|P|$ and $Q_j(x)=|x-z_j|^2$. At each $x\in[-1,1]$, increase every squared distance by the same amount until the product reaches $e^2 M^2$ or that amount reaches one.

$$
h(x)^2=\max\{s\in[0,1]:\prod_j(Q_j(x)+s)\le e^2M^2\},
\qquad R_x=\min_j\sqrt{Q_j(x)+h(x)^2}.
$$

A marker must be in $[-1,1]$. The markers together must meet **every** interval $[x-R_x,x+R_x]$. If the fewest possible markers is $m$, the theorem uses $r=\max(2,m)$. Smoothing the squared distances matters. Evaluating $P$ at $x-ih$ would add a further term $2h\operatorname{Im}z_j$ for nonreal roots.

## Two checks give the exact count

1. The file lists candidate markers. The checker subdivides the whole interval and proves that on each piece one marker suffices. For a proposed marker $a$, the difference $(x-a)^2-Q_j(x)$ is affine, so its maximum on a piece is attained at an endpoint. Convexity gives the required upper bounds on each $Q_j$ as well.
2. The file gives an equal number of pairwise disjoint intervals. Each contains one required test interval. They must be hit by different markers.

Integers in `points` and the center-radius pairs in `witness` are measured in units of `1/B`. The search uses samples to propose points. Acceptance uses root disks, a two-sided enclosure of the full norm, rational bounds on $e^2$ and the two interval arguments. A failed proposal is inconclusive.

From `problems/parallel-qsp/software` run

~~~sh
python3 -BO markers_check.py ../joins/cos-16-2-4.json ../markers/cos-16-2-4.json --optimal
python3 -BOu marker_batch.py ../markers
~~~

The batch rebuilds the target polynomial independently of each [root file](../joins/) and checks every table entry. To regenerate proofs use `python3 -BOu marker_batch.py example/markers --build`. Completed files are checked on restart. In the single-case commands `--input FILE` also binds the proof to a separate coefficient list. The reader ignores the allocation in the root file.

The [interval count paper](../paper/spread.pdf) gives the upper exponent $5/6+o(1)$ for any subpolynomial number of markers. The first figure uses the degree-32 cosine case. Run `python3 -BO ../markers/figure.py --check ../paper/spread.tex` from `software` to verify the input, check the three disjoint witnesses and compare the generated TikZ with the embedded figure.

A different computation asks how many markers are needed per distinct root as the order of a Chebyshev filter grows. The [interval chains](../orbits/) certify eleven parameter ranges. The exact asymptotic coefficient for the squared filter is $372/439$. It does not imply that rounding $372m/439$ gives the right count at a given order $m$.
