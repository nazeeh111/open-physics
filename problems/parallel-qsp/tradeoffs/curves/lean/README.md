# An exact reduction from all bounded lifts to one level

This is the Lean 4 supplement to the section on the level formula. It proves that the worst cost at a fixed finite height ceiling is attained twice over. One maximizing lift is continuous. Another needs at most one raised location per factor. These lifts may differ. Even for two real roots, a single raised location can be insufficient.

## The statement

Fix a nonempty finite list of pairs $(a_t,b_t)$ and give each occurrence a factor label $j$. Repeated pairs are allowed, as are unused labels. For $-1\le x\le1$ and $0\le y\le V$, put

$$
 d_t(x,y)=\sqrt{(x-a_t)^2+b_t^2+y^2},\quad
 F_j(x,y)=\prod_{t\text{ labelled }j}d_t(x,y),\quad
 F(x,y)=\prod_t d_t(x,y).
$$

Write $M(u)=\sup_x F(x,u(x))$ and define $M_j$ in the same way. The lift $u$ can be any function into $[0,V]$. It need not be measurable or continuous. The height ceiling $V$ can be zero. For $M(0)\le p\le M(V)$, let $c_p(x)$ be the greatest height $y$ with $F(x,y)\le p$. Then

$$
 \sup_{u}\frac{\prod_j M_j(u)}{M(u)}
   =\max_{M(0)\le p\le M(V)}
      \frac{\prod_j M_j(c_p)}{p}.
$$

The joint map $(p,x)\mapsto c_p(x)$ is continuous. A maximizing level gives a continuous maximizing lift $c_p$. There is also a maximizing lift equal to zero outside a finite set of size at most the number of labels. The proof works for each fixed assignment. It does not select a balanced assignment, prove the asymptotic signing bounds, or assert attainment when the height ceiling is removed.

## Why only one level matters

At each horizontal location, invert the strictly increasing full product after clipping the desired value into its attainable interval. For fixed height $y$, the inequalities $y<c_p(x)$ and $c_p(x)<y$ become strict inequalities between continuous real functions. This proves joint continuity, including the endpoints. At a point maximizing $F(x,V)$ the clipped value equals $p$, so $M(c_p)=p$. If $M(u)=p$, every tested height is at most the clipped inverse. Increasing to $c_p$ preserves the denominator and can only increase each factor supremum.

To prove attainment, maximize a continuous function of $p$ and one location $s_j$ per factor,

$$
   (p,s)\longmapsto \frac{\prod_j F_j(s_j,c_p(s_j))}{p}.
$$

The domain is compact. For every admissible $p$ the continuous lift has a maximizing location for each factor. Thus the compact optimization is exact even when the original competitor fails to attain one or more of its suprema. Keep the chosen heights at the image of $j\mapsto s_j$ and set all other heights to zero. Every selected value survives, and the denominator cannot increase. The resulting cost is therefore optimal.

## Why two sites can be necessary

Give the roots $-1$ and $1$ different labels and set $V=1$. The exact worst ratio is

$$
 C=2+\sqrt5.
$$

Indeed $p=M(u)\ge1$ by testing zero. For either row distance $A$ and the other distance $B$ at the same location, $A^2\le B^2+4$ and $AB\le p$. If $A^2>Cp$, then $B^2>(C-4)p$, since $p\ge1$. Multiplying contradicts $C(C-4)=1$. Both row suprema are at most $\sqrt{Cp}$.

Raise both endpoints to $\sqrt{C-4}$ and set all other heights to zero. At each raised point the two squared distances are $C$ and $C-4$. Off the endpoints their product of distances is $1-x^2$. Hence $p=1$ and the ratio is $C$. If at most one point is raised, one row stays at most two everywhere. At the raised point the nearer endpoint has squared distance at most two. At every unraised point both distances are at most two. Since $\sqrt{Cp}>2$, this forces strict loss. The example proves sharpness of the support bound at two labels.

## Formal coverage

| File | Main declarations |
|---|---|
| `RobustLevels.lean` | `Lift.Model.cap_joint`, `cap_iff`, `cap_peak`, `global_sample`, `keep_samples`, `level_max`, `level_formula` |
| `DistanceProducts.lean` | `Lift.Roots.problem`, `partition`, `formula`, `witnesses` |
| `SharpPair.lean` | `Lift.Pair.achieved`, `exact_sup`, `one_site_lt` |
| `AxiomChecks.lean` | One dependency report per explicit declaration in the preceding files |

The general theorem allows a compact nonempty horizontal space, a preconnected linearly ordered height space with bottom and top and its order topology, and finitely many jointly continuous nonnegative monotone factors. The full payoff must be jointly continuous, strictly increasing in height and positive somewhere at the bottom. The abstract proof does not need it to equal the product of the factors. The root specialization verifies that identity, all the hypotheses, and strict increase even if some distances vanish at height zero. The positivity witness follows by excluding the finite set of root projections from the real interval.

## Reproduction

Use Lean and mathlib 4.19.0 and Python 3.9 or later. In this directory, with elan managing Lean, run

~~~sh
lake update
lake exe cache get
lake env python3 -B audit.py
~~~

If the pinned Lean toolchain and compiled mathlib are already available on `PATH` and `LEAN_PATH`, run `python3 -B audit.py` directly. The checker builds all local Lean files anew in a temporary directory with warnings promoted to errors. It verifies 77 dependency reports, allowing only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. A negative control must fail when the exact supremum theorem is given the false value 73. The script uses only the Python standard library. The source contains no admissions or added axioms.
