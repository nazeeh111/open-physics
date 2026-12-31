# Distance curves for four spatial masses

We use the [dimension bound](adjacent-boundary.md), the [local calculations for curves](scope.md), and the finite velocity-fiber argument in the [two-pattern proof](../two-modes.md). The local expansions are taken in the algebraic curve field. No continuation of the physical orbit to every complex time is assumed.

**Proposed result.** In the Newtonian problem with four equal positive masses in three dimensions and scalar inertia constant on an open collision-free interval, the signed mutual distances cannot have algebraic dimension one. In particular, if at most one signed length is algebraically independent over the complex constants, the motion is a relative equilibrium. The two-dimensional distance case is handled separately by [the incidence proof](surface-incidence.md) and [the three-spoke exclusion](star-line.md). Neither a proof nor a counterexample to the unrestricted question is claimed.

A nonconstant meromorphic function on the smooth projective normalization of an algebraic distance curve has a pole. At a pole, divide all six signed distances by any one of maximal pole order. Those with nonzero limit are the **maximal edges**. The inertia identity requires at least two, and the nonzero fixed potential permits at most five. Local expansions take place on a finite extension of the distance field, including reduced phase products and frame coordinates. This need not mean that the physical coordinates are Laurent series in physical time.

## Proof map

| Maximal edges | Exclusion |
|---|---|
| Five | [Single exceptional length](curve-single.md). |
| Four | [Two exceptional lengths](curve-two.md) requires the complementary pair to be disjoint, with both physical lengths bounded. The initial [cycle reduction](cycles.md) then gives two units. The [equal-mass cycle analysis](equal-cycles.md) gives boundedness of all three complementary **signed length sums**. |
| Three forming a path | [Leading pole ratio](curve-path.md) and [incompatible potential coefficients](path-exclusion.md). |
| Three forming a triangle | This gives rank three. For equal masses it is already excluded by the leading frequency ratio $M/m_{\rm center}\ge9$ in [the full-rank calculation](curve-rank.md). The [star calculation](full-star.md) here removes all its exceptional positive-mass cases as well. |
| Three forming a star | [Inner triple reduction](star-reduction.md) and [equal inner masses](equal-star.md). |
| Two adjacent | [Adjacent calculation](adjacent-maximal.md), using the estimate clarification below, and [tied masses](tied-adjacent.md). |
| Two disjoint | [Full-rank matching](matching.md) and [rank-two rectangle](rectangle.md), for arbitrary positive masses. The latter also explains why rank one is impossible here. |

The mixed-product estimate (4) of the adjacent calculation works for $r>-1,b_0>-1,2r<1+2\gamma$ in its two applications. No upper bound on the orders of zeros is needed. This is the correction in the independent curve review. Directly, since the off-diagonal product $X$ has order $-2$, the projection onto $u,w$ has coefficients of orders at least $0,2r+2$ for $h u'$ and strictly positive, at least $2r+2$, respectively, for $v$. The squares of both projections are $O(z^{2r})$. The omitted force in $h^2 u\cdot u''$ has order at least $1+2\gamma>2r$. Thus the normal terms are $O(z^r)$, as needed even at a rapid zero.

The four-edge row is a **global** argument. When all other rows have been excluded for the equal masses, each complementary signed length sum has no pole anywhere. At a remaining pole the two bounded binary lengths have equal cubes, and their constant sum times the potential must be either 1 or 4 after unit-mass normalization. On the physical arc it must exceed 4. This is the final contradiction. Constant distances imply uniform planar rotation by the argument in [the last section of the entire-trajectory note](../continuation/entire.md), without needing that note's complex continuation hypotheses.

The [surface implication](equal-surface.md) records what survives for dimension two. It distinguishes non-invariant divisors from moving projective limits.

## Checks

Use Python without optimization, because assertions are part of the checks. From this directory, run

```sh
python3 -B forced_check.py
python3 -B check_direct.py
python3 -B check_scalar.py
python3 -B check_three.py
python3 -B star0.py
python3 -B star1.py
python3 -B starlog.py
```

The first two checks need only the Python standard library. The remaining checks use the available SymPy installation in the Python environment.

* [forced_check.py](forced_check.py) recomputes the [sparse series](exp.py) and tests the exact obstructions through shifted order 4 in sign classes A and B, and through order 10 in class C. In C it proves coprimality in characteristic zero via a degree-preserving modular resultant check. The modulus is 101 and the respective images of $i,r,a$ are $10,26,23$. These are coefficients of a hypothetical Puiseux germ at infinity, not the first ten inertia derivatives of real initial data.
* [check_direct.py](check_direct.py) compares the sparse recurrence to an independent unshifted nine-component equation solve over the field with 101 elements, using inverse roots computed by squaring. It uses three test tuples per sign class at the same finite orders. The test tuples are diagnostic, not the coprimality proof.
* [check_scalar.py](check_scalar.py) checks selected identities for the radial equations, the ellipse bound in the rectangle argument, and the adjacent tie. [check_three.py](check_three.py) checks the signed collinear resultants and the singular two-mode force branches on the inner triangle.
* [star0.py](star0.py), [star1.py](star1.py), [starlog.py](starlog.py) check the full-rank three-spoke obstruction for arbitrary positive masses, going beyond what is needed for equal masses. The finite resonant computation is through power $8/3$, and the logarithmic calculation through power 3. Shared Fourier coefficient operations are in [star1lib.py](star1lib.py).

These are exact algebra calculations and finite cross-checks. The analytic and geometric arguments have not been verified in a proof assistant.

An optional additional check for a two-dimensional boundary appears in [surface.md](equal-surface.md). It uses `python3 -B check_surface_equal.py`, which imports the existing polynomial test in `check_surface_star.py`. This is separate from the curve argument.
