# Marker counts for Chebyshev filters

A marker is a point that meets a required interval. A set of markers must meet every such interval. The [finite certificates](../markers/) count them for particular polynomials. Here the question is what fraction is needed as the order $m$ increases.

For fixed positive integer $p$ and $a\ge0$ use the response

$$
R_{m,p,a}(x)=\left(\frac{T_m(x)^2+a^2}{1+a^2}\right)^p,
\qquad A=e^{1/p}\sqrt{1+a^2}.
$$

The minimum count divided by $m$ tends to a continuous function $d(A)$. The [paper](../paper/spread.pdf) proves the limit and explains why every rational fraction between zero and one occurs on a whole interval. The [proof table](certified.csv) gives eleven such ranges. Their ends are certified interior points. They need not be the widest possible ranges.

| Response | Minimum number of markers | Optimal direct cost for even $m$ |
| --- | --- | --- |
| $T_m^2$ | $(372/439)m+O(1)$ | $3+2\sqrt 2$ |
| $T_m^4$ | $m$ exactly | $1$ |
| $((T_m^2+e-1)/e)^2$ | $(372/439)m+O(1)$ | $1$ |

The first and third have the same limiting fraction. Their optimum costs differ. To check an allocation for the power family, use the [power optimizer](../powers/). The amplitudes of the direct and signed methods for the first row also follow from the [quartic formulas](../quartic/).

## Why 372 and 439 appear

The interval endpoints have a periodic limiting description in the angular coordinate. Start with one center and advance until the next interval just touches the first. Repeating this rule gives an increasing map that commutes with a shift by one. The map need never be iterated to numerical convergence.

* The first list in [the certificate](chebyshev.json) starts at zero. Its 372 steps travel 439 periods with a strict overlap at every step.
* The second list starts at one quarter. It travels the same distance with strict separation at every step.

The touching rule goes farther than the first chain and less far than the second. Iteration bounds its long-run advance from below and above by the same number, $439/372$. The density is the reciprocal. The strict margins persist throughout $|A-e|\le10^{-8}$.

## Check an archived proof

From `problems/parallel-qsp/software` run

~~~sh
python3 -BO marker_orbit_check.py ../orbits/chebyshev.json --e
python3 -BO marker_orbit.py ../orbits
python3 -BO ../orbits/figure.py --check ../paper/spread.tex
python3 -BOm unittest test_marker_orbit
~~~

To regenerate the data in a separate directory, run `python3 -BO marker_orbit.py example/orbits --build`. The batch rechecks existing proof files and creates missing ones. It rejects any mismatch with an existing table. The search uses floating point to propose centers. The independent reader uses integers and fractions, with no imports from the search. Its strict inequalities remain active with Python optimization enabled.

Each file stores the number of steps and the total advance, two bounds on $A$, and two lists of centers and radii. Divide each parameter, center and radius integer by $10^{10}$. The last step returns to the first center plus the advance. Each radius is enclosed to 100 grid units. Since the true radius increases with $A$, verification uses the lower parameter for coverage and the upper parameter for separation. The reader bounds $\pi$ using the alternating arctangent series, bounds $e$ by a factorial sum, and rounds each term of the cosine and hyperbolic cosine series outward.

The data certify particular parameter intervals for the limiting problem. The passage from the original polynomial to that limit and the bounded remainder are analytic parts of the paper. In particular, rounding $(372/439)m$ need not give the finite minimum.
