# Continuing the second derivative from terminal segments

This is a refinement of the hypotheses in [the corrected chord proof](interior.tex), [the area calculation](areas.tex) and [the curvature estimate](curvature.tex). Let $h$ be the corrected graph height and let $d$ be planar distance to the nearest projected vertex, clipped at $.14$. The derivative norms below are Frobenius norms in the orthonormal graph coordinates. Keep the same regular joined center, locked tip frames, prescribed mirror parameters and raw graph and correction rules. The numerical hypotheses for this test are

$$
\begin{aligned}
 d^{.36}|D^2h|&\le b_f,\qquad (b_1,b_2)=(.149,.225)
 &&\text{on terminal segments},\\
 d^{1.36}|D^3h|&\le .11,\qquad d^{2.36}|D^4h|\le .243
 &&\text{on regular segments}.
\end{aligned}
$$

Use the matching of lower derivatives at each piecewise analytic switch as in the chord proof. Each terminal segment has parameter length $.006$ measured from a true vertex. On 12 and the straight axis there is one such segment in each half-edge. On 24 and 48 there are two. Include the straight axis of the second pentagon. On 48 use the chord coordinate of the corrected curve. For a formulation without assuming global monotonicity, these bounds are required at all points in their respective coordinate ranges. For the continuation, the higher derivative bounds apply on each branch reached from the relevant end until its first possible slope stop.

## The proposed step is justified before solving for its endpoint

The programs [hessian.py](hessian.py) and [hessian.cpp](hessian.cpp) use the intersection solver in [chord.cpp](chord.cpp). The new verification uses the original second-derivative hypothesis only to enter the regular portion. From a true vertex continue through the terminal segment by the original slope and angle tests. On 12 start at $A$ and increase the coordinate to the midpoint. On 24 start at $D$ and continue to within $.006$ of $A$. On 48 continue from **both** ends to the central coordinate. As in the original proof the two middle solutions must belong to a common uniqueness box. Only the prescribed affine range on 24 is needed to identify its final regular endpoint.

A first stop would occur if the slope reached $.11$ on a first-type graph or $.175$ on the second type. Before such a stop the same speed ceilings $V=.30,.51,.51$ on 12, 24, 48 and the same separating cones as in the chord proof hold. They use the normal pair and slope ceilings alone. The nonincident vertices are still separated from the arcs by more than $.14$. For $x\le s\le y$ within a regular portion the following are lower bounds for $d$, with each further clipped at $.14$.

| Family | Lower bound |
| --- | --- |
| 12 | $.292 x$ |
| 24 | $.327\min(x,1-y)$ |
| 48 | $.47\min(x,1-y)$ |

The first two use the prescribed second coordinates. To see the third before the small-angle test, put $t$ equal to the distance of the chord coordinate from the starting end of the continuation. The spatial displacement is at least $.483t$ by the chord projection. The component in the reference normal has magnitude at most $.175\cdot.51t$ by integrating the gradient along the projected curve. The square root of the difference of their squares exceeds $.47t$. The opposite vertex stays at projected distance above $.14$ on this half by the perpendicular displacement estimate in the chord proof. This derivation avoids using the small-angle conclusion in a proof of its hypotheses.

Write $d_-$ for the lower distance from the table, $H_3=.11d_-^{-1.36}$ and $H_4=.243d_-^{-2.36}$. For a step of coordinate length $u$, in either direction, put $L=Vu$. At the starting sample use upper bounds $m_f$ for $|\nabla h|$ and $a_f$ for $|D^2h|$. At arclength $l\le L$ the slope and Hessian are bounded respectively by

$$
 m_f + a_f l + H_3 l^2/2,\qquad a_f+H_3 l.
$$

These follow by integrating along the projected foot, with speed at most one relative to spatial arclength. Check the first bound at $l=L$ against the slope threshold on every receiver. As the integral through any first crossing is subject to the same estimate, a successful test excludes a crossing before the new sample.

There is one further check needed before using the old subroutine. Its linear prediction for the next spatial point used a remainder with a constant Hessian ceiling. Let $a$ be the maximum of the starting $a_f$ on the graphs determining the curve. These are the two $F_1$ copies for 48 and the single curved graph on each mirror. With $m$ the affine parameter covector and $K=1.25$ on mirrors or $2.24$ on 48, the proof there gives the variable acceleration ceiling

$$
 |G''(s_0\pm v)|\le K |m| V^3 (a+H_3Vv),\quad 0\le v\le u.
$$

Twice integrating bounds the prediction error by

$$
 \frac{K|m|V^3u^2}{2}\left(a+\frac{H_3 L}{3}\right).
$$

The program verifies that the parenthesis fits inside the numerical multiplier actually used by the solver. This is a comparison of two numbers. No validity of the old pointwise Hessian ceiling over this new regular step is assumed. If either preliminary test fails the interval is split before attempting the solve. The raw interval Jacobian and its determinant are then verified exactly as in the chord proof. The corrected Hessian at the new endpoint follows by the incidence identities there.

## The weighted bound between samples

Put $C=H_4+K(a+H_3L)H_3$. The curvature of the spatial intersection has magnitude at most $K(a+H_3L)$. The chain rule now gives the bound $C$ for the second derivative of the Hessian matrix with respect to arclength. Let $r\in[0,1]$ be the fraction of actual arclength traversed on the step. Let $a_f,b$ be the upper norms at its ends and $d_A,d_B$ upper bounds on the clipped distances at these same points. Then

$$
\begin{aligned}
 |D^2h| &\le (1-r)a_f+rb+(CL^2/2)r(1-r),\\
 d &\le\min(.14,d_A+rL,d_B+(1-r)L).
\end{aligned}
$$

The first is the secant inequality for the matrix and the second uses the Lipschitz property of distance. Upper distances at samples are obtained directly by projecting the difference to a specified vertex and rounding the length outwards. The test divides the unit interval for $r$ into 32 equal parts. It bounds the affine term, the quadratic term and the distance separately on each part. Their combination tests exactly the desired upper bound for $d^{.36}|D^2h|$. Subdivision of the original coordinate step is available when this test is inconclusive. A successful test on both closed halves covers the parent interval.

The two half-continuations on 48 meet at a single solution because their raw boxes are within $10^{-12}$ in sum norm, and the same interval Jacobian test succeeds on a common $10^{-11}$ neighborhood. Together with simplicity this excludes a skipped piece of the edge.

## The straight axial side

On the half axis write $w$ for its length and $s$ for the affine parameter from the midpoint. Thus $d=\min(.14,w(1-s))$. At an interior point on this side the correction imposes zero height along the axis. Its other second partials $h_{uu}$ and $h_{uv}$ equal the raw partials by the endpoint and axial masks, as in [the curvature estimate](curvature.tex). For $x\le s\le y$ within the regular portion one therefore has

$$
 d(s)^{.36}|D^2 h(s)|\le
 d(x)^{.36}\left(|D^2h(x)|+.11\,d(y)^{-1.36} w(y-x)\right).
$$

Only nine panels are needed. Their endpoints are $0,1/4,1/2,3/4,7/8,15/16,31/32,63/64,127/128,.994$. The regular axial estimate uses only the third derivative. No second derivative estimate away from an initial sample enters this integration.

## Result and replay

The [checked transcript](hessian.txt) gives the following bounds for $d^{.36}|D^2h|$. A single row for the free junction includes both incident first-type receivers. The program tests every one of the 120 panels over its full length.

| Family | Panels | First type | Second type |
| --- | ---: | ---: | ---: |
| 12 | 34 | .145912599 | — |
| 24 | 39 | — | .219774994 |
| 48 | 38 | .148064591 | .150730074 |
| 8 | 9 | — | .197450360 |

Run from the Kelvin root with Python 3.11 or newer and a C++17 compiler with signed 128-bit integers.

```sh
python3 -B investigations/interior/hessian.py
```

The [driver](hessian.py) combines the shared geometric definitions before the entry point of [chord.cpp](chord.cpp) with the continuation routine in [hessian.cpp](hessian.cpp). It prints step progress to standard error and the final certificate to standard output.

## Scope

This supplies the regular-edge part of the second-derivative assumption in all three companion arguments. The resulting second derivatives can then be used in those arguments in the ordinary forward order. No table of sample Hessians, reconstructed speed intervals, stationary solution or result of a spectral elimination enters the continuation. The input driver reuses the pinned coefficient stream. Its signed targets are parsed for layout compatibility and never used by the tests in this program.
