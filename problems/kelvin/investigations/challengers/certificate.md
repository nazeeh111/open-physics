# Exact verification of a periodic quadratic foam

The floating-point solver proposes one cyclic list for each wall. The
independent [verifier](certify.py) uses only the rounded integer data.
A list contains the two incident site indices, the lattice offset of the
second, a common center and the rim vertices. It also gives a middle
value on each radial edge and rim edge. Each pair of consecutive vertices
forms one triangular patch with the center.

## Closing the cells

Work in twice the stored integer coordinates. Convert each quadratic
Lagrange triangle to Bernstein form. The corner controls are the doubled
corner values. If a midpoint has stored value $M$ between stored corners
$U,V$, the corresponding control is $4M-U-V$.

The two incident cells use opposite orientations of the same patch,
translated back to their own lifts. Within a wall the fan has common
radial controls by construction. Within a lifted cell each directed
quadratic rim arc occurs exactly once and has exactly one reverse.
The checker also tests connectedness, three incident walls per rim
vertex, Euler characteristic two, distinct corners of each face and
uniqueness of adjacent cell labels including translations.

Write $P$ for the patch, $J=P_u\times P_v$ for its oriented area vector
and $(1-u-v,u,v)=(\lambda_0,\lambda_1,\lambda_2)$ for its barycentric
coordinates. The determinant of the cone from site $X$ has factor
$(P-X)\cdot J$. The volume is
$$
 V_X=\frac13\int (P-X)\cdot J.
$$
For the opposite site $Y$ use $(Y-P)\cdot J$.
Both factors have degree at most four. The verifier checks every
degree-four Bernstein coefficient strictly positive, before and after
the volume correction. Every degree-four basis polynomial integrates to
$1/30$ on the parameter triangle. Multiplication by 12 clears all the
denominators in the Bernstein products, so summing the scaled
coefficients gives $1080 V_X$.

## Equal volumes without a symmetry assumption

Let $D$ be the determinant of the doubled period lattice and $N$ the
number of sites. The target is $D/N$ before the final dilation.
The verifier checks the total cone volume $D$ and routes individual
volume differences along a spanning tree of wall adjacencies.

On one wall move every patch by $v\lambda_0$ with the same vector $v$.
This leaves its rim fixed. The signed change of the first cell volume
is linear in $v$. In the determinant of the swept family
$P+s v\lambda_0$ all terms containing two copies of $v$ vanish.
Thus the change equals
$$
 v\cdot\sum_{\rm patches}\int \lambda_0 J
 = \frac{v}{60}\cdot\sum_{\rm patches}\sum_{|\alpha|=2}
 (\alpha_0+1)J_\alpha .
$$
Here $J_\alpha$ are the quadratic Bernstein coefficients.
Use the largest absolute component of this last vector sum to choose
a coordinate direction. Starting at the leaves, solve for one rational
displacement per tree edge. The program recomputes **all** cone volumes
from the corrected rational patches and checks $NV_i= D$ exactly.

## Why the cones cover space

Map the cone parameters to $X+s(P-X)$, $0\le s\le1$, on the period
torus. The Jacobian is positive for $s>0$ in the chosen orientation.
The almost-everywhere multiplicity of the union of the parametrizations
is an integer-valued integrable function. Its distributional gradient
vanishes. Indeed, integrating a smooth periodic divergence against
the multiplicity and pulling back to the cone domains yields the boundary
fluxes. They cancel on paired walls and paired radial sides by the
exact trace checks. The apices carry no area.

Hence the multiplicity is constant almost everywhere. The total volume
test forces it to be one. Lifting back gives a partition up to null sets.
A point interior to a patch has opposite one-sided neighborhoods from
the two adjacent cones by the inverse function theorem. No distinct
patch interior can meet it, since the open images of the adjacent cones
would then overlap. The remaining patch edges and corners have zero
area. Thus the area integral counts each shared wall once.

## Enclosing the area

For each patch clear a common positive denominator $d$ from its controls.
In this paragraph $J$ is the Jacobian vector after this clearing, so
divide the integrated area by $d^2$. For an integer $q>0$ near the
Jacobian length write $x=|J|^2/q^2-1$. The largest absolute Bernstein
coefficient of $x$ gives a verified bound $|x|\le\rho<1$.
The polynomial part of
$$
 |J|=q\sum_{k=0}^{M}{1/2\choose k}x^k + R
$$
is integrated exactly by monomial moments
$\int\lambda^\alpha=\alpha_0!\alpha_1!\alpha_2!/(|\alpha|+2)!$.
The later binomial coefficients decrease in absolute value. Therefore
$$
 \left|\int R\right|\le
 \frac{q}{2}\left|{1/2\choose M+1}\right|
 \frac{\rho^{M+1}}{1-\rho}.
$$
The code uses $M\le12$ and rounds each area endpoint outward at scale
$10^{16}$. Finally it multiplies the sum of physical walls by
$2(N/D)^{2/3}/N$ to obtain mean full area at volume one. The fractional
power is bracketed by comparing cubes of integers. No floating-point
result enters these bounds.
