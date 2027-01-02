# Independent replay of the patch fields

From the project root run the following with Python 3.11 or newer.

```sh
python3 -I -B investigations/patchfields/independent.py 12 investigations/patchfields/fields12.xz
```

[Verifier](independent.py) · [Transcript](independent.txt) · [Graded controls](../refinement/graded66.json)

The full flux is strictly between **5.288337861296404** and **5.288337861296405**. Independent reconstruction gives the same separate-component divergence bound **7.715023881245449** as the primary calculation. Retaining the common coefficient index improves it to **7.661219430548884**.

## Geometry and traces

The verifier uses [the independent Cartesian implementation](../../checks/area_independent.py) to reconstruct the unweighted Voronoi skeleton, polynomial coefficients and moments. It recomputes the normal displacement from the equation for volume two, then checks both volume totals and the signs of every cone determinant. It imports neither the field-design code nor the primary verifier.

The nodal tests compare all pairs including the zero field. On fan boundaries the nonzero barycentric weights label the incident site groups. A common translation is removed from all participating sites before comparing their vectors. The check covers 26,228 common nodes and compares all interior values on the 108 duplicate fan images as well.

## Exact integration

On a fine triangle let $(u_j,v_j)$ be its three integer grid vertices, with actual parameters $(u_j/n,v_j/n)$. For the hat at vertex $i$, include that vertex twice in the following product. The integral of the hat times the monomial $u^a v^b$ equals

$$
\frac{a!b!}{(a+b+3)!\,n^{a+b+2}}
[x^a y^b]\prod_{j\in(0,1,2,i)}(1-u_jx-v_jy)^{-1}.
$$

The brackets select a coefficient. This follows by expanding the monomial in barycentric coordinates and integrating their powers. Repeating factor $i$ supplies the extra factor from the hat. The code checks reproduction of the constant and both coordinates against all 66 monomials through degree ten. Flux uses the oriented Jacobian and the first two labels' vector difference. Double counting walls and dividing by eight cells gives the factor $1/4$.

## Divergence

For each owner let $V$ be the position relative to its site and $J=X_u\times X_v$. The three dual vectors are $J$, $X_v\times V$ and $V\times X_u$, divided by $V\cdot J$. Their nine components are converted from Cartesian powers to degree-16 Bernstein coefficients. The denominator coefficients have a common strict sign, so the vector of nine ratios is a convex combination of the simultaneous coefficient ratios.

For any alternative, the two derivatives of the vector difference on a fine triangle are constant. The difference itself is an affine combination of its three vertex values. Thus the divergence is bounded above by the maximum of the contractions over all three vertices and all 153 coefficient indices. Separate component boxes first exclude cases that cannot raise the running maximum. Of 414,720 cases including the zero alternative, 749 needed this joint test. The transcript records the maximizing indices. This bounds the divergence almost everywhere on the reference cones and does not claim that the upper bound is attained.
