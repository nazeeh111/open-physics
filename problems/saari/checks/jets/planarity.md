# Exact planarity near the common circle

Keep the hypotheses of the [dominant-primary result](dominant-primary.md),
with any fixed number $k\ge 2$ of light bodies. After a fixed scaling and
rotation, the limiting circle has unit radius, angular speed one and axis
$e_3$. **All sufficiently late members of the sequence are planar.**
The plane is perpendicular to angular momentum. The proof below also
controls the time dependence of perturbations within that plane.

We use the same analytic curve selection argument as before. The
conditions imposed on initial data can include further local analytic
equations and strict inequalities. In particular, if there were infinitely
many nonplanar members one could select an analytic arc of such members
through the limit. For this purpose nonplanarity can be expressed by
rank three of the matrix of all initial relative positions and velocities.
Rank at most two gives an invariant plane by uniqueness. Use $u$ for the
arc parameter and $\epsilon=c u^L+O(u^{L+1})$ with $c>0$.

## A rotating frame and its time frequencies

Write $M=1+\epsilon\sum_i b_i$, $\mathcal I=I/\epsilon$, and let
$\mathcal C$ denote barycentric angular momentum divided by $\epsilon$.
In primary-relative coordinates,

$$
\mathcal C=\sum_i b_i y_i\times y_i'
-\frac{\epsilon}{M}\left(\sum_i b_i y_i\right)
\times\left(\sum_i b_i y_i'\right).
$$

This extends analytically and has nonzero limit $(\sum_i a_i)e_3$.
By a time-independent rotation depending analytically on $u$, align
$\mathcal C$ with $e_3$. For example orthogonally project a fixed
horizontal axis to its perpendicular plane and normalize. Rotate the
frame about $e_3$ with constant speed
$\omega=|\mathcal C|/\mathcal I$, which tends to one.
Put $Jx=e_3\times x$ and $x_i=\exp(-t\omega J)y_i$.
The equations in this frame are

$$
(D+\omega J)^2 x_i=-x_i s_i^{-3/2}+\epsilon f_i(x),\qquad
s_i=x_i\cdot x_i,
\tag{1}
$$

where $D=d/dt$ and
$f_i(x)=\sum_{j\ne i}b_j(x_j-x_i)/|x_j-x_i|^3-\sum_j b_j x_j/s_j^{3/2}$.
At $u=0$, $x_i$ is the constant vector
$Y_i=(\cos\theta_i,\sin\theta_i,0)$.

**Claim.** On every such arc, every coefficient of the Taylor series of
$x_i$ in $u$ is a polynomial in time.

Initially one knows that each coefficient is a finite sum of
$P(t)\exp(\mathrm i m t)$, where $P$ is a polynomial and $m$ an integer.
Indeed the linear operator on each successive unknown is

$$
D^2+2JD+e_3 e_3^T-3Y_iY_i^T.
$$

In the basis $Y_i,JY_i,e_3$ its planar characteristic polynomial is
$z^2(z^2+1)$ and the normal equation is $D^2+1$. The forcing is a polynomial
in earlier coefficients, with constant coefficients from the Taylor
expansion at the collision-free limit. This proves the assertion by
induction and solution of constant coefficient equations.
The frequency decomposition is unique, by the linear independence of
polynomial multiples of distinct exponentials.

Suppose some nonzero frequency occurs. Let $p>0$ be the first degree
in $u$ at which this happens. A term of frequency $m$ and degree $n$
satisfies $n\ge p|m|$. This follows inductively by multiplication in
the forcing, since the homogeneous equations add only frequencies
$0,\pm1$. Call $n-pm$ its weight. All weights are nonnegative and add
under multiplication. In particular the weight-zero terms use only
$m\ge0$. They are constant multiples of $z^m$ with
$z=u^p\exp(\mathrm i t)$. At $m=1$ there is no forcing at that frequency
and the homogeneous frequency is semisimple. For $m\ge2$ the product
forcing at weight zero has constant amplitudes by induction and the
linear operator is invertible at that frequency.

## The terms of weight zero

Denote the series formed from the weight-zero terms of $x_i$ and $s_i$
by $X_i(z)$ and $S_i(z)=X_i\cdot X_i$, using bilinear dot products.
All calculations here are formal. At weight zero $D=\mathrm i z\,d/dz$,
$\omega=1$ and $\epsilon=0$. Equation (1) is the Kepler equation in
rotating coordinates. The conserved specific energy is the constant
$-1/2$, since a formal power series killed by $D$ is constant. It follows
that

$$
D^2 S_i=-2+2S_i^{-1/2}.
\tag{2}
$$

If $h_i$ is the coefficient of $z$ in $S_i$, then for each $m\ge1$
the coefficient of $z^m$ is $(-1)^{m-1}c_m h_i^m$ with $c_m>0$
independent of the body. To see this, take $c_1=1$ and move the
linear term in $S_i-1$ to the left of (2). At $m\ge2$ the multiplier is
$1-m^2$. In every higher binomial term of order $j\ge2$ the binomial
sign $(-1)^j$ times the inductive product sign $(-1)^{m-j}$ equals
$(-1)^m$, with a strictly positive magnitude coefficient after factoring
out $h_i^m$. Thus the recursion gives the stated signs.

The weight-zero inertia is $\sum_i a_i S_i$. Constancy gives
$\sum_i a_i h_i^m=0$ for every positive $m$. Grouping equal nonzero
$h_i$ would give a nonsingular Vandermonde system on their positive
group weights, using the first as many powers as groups. Therefore each
$h_i=0$ and $S_i=1$.

Now (1) at weight zero is linear. Set $e_+=(1,\mathrm i,0)$ and
$\zeta_i=Y_i\cdot e_+=\exp(\mathrm i\theta_i)$. The only positive
frequencies in $(D+J)^2 X_i=-X_i$ are a vertical frequency 1 and the
planar frequency 2 in the direction $e_+$. The constraint $S_i=1$ gives

$$
X_i=Y_i+l_i z e_3-\frac{l_i^2}{2\zeta_i} z^2 e_+,
\qquad
(X_i-X_j)\cdot(X_i-X_j)=d_{ij}^2+
\zeta_i\zeta_j(l_i/\zeta_i-l_j/\zeta_j)^2 z^2,
\tag{3}
$$

where $d_{ij}=|Y_i-Y_j|>0$. At least one $l_i$ must be nonzero since a
frequency at degree $p$ exists and real coefficients give conjugate
frequency pairs.

## The first contribution of the pair forces

For $v_i=(D+\omega J)x_i$ the scalar radial equation is

$$
(D^3+D)s_i=-(s_i^{-3/2}-1)D s_i+
\epsilon\big(6v_i\cdot f_i+2 x_i\cdot (D+\omega J) f_i\big).
\tag{4}
$$

At each fixed weight $0\le w<L$, only finitely many frequencies occur
in $s_i$. The weight-zero case has just been proved. For the induction
step the nonlinear term on the right of (4) uses at least two factors
of positive weight since $S_i=1$. At weight $w$ only finitely many
products of lower weights occur, each with finite frequency support.
The force term vanishes below weight $L$. On the left $D^3+D$ can
introduce only homogeneous frequencies $0,\pm1$ on solving for $s_i$.
This proves the induction.

At weight $L$, the combination $\sum_i a_i s_i$ still has finite frequency
support. In fact the other terms in $\mathcal I$ at that weight use
either lower weights of $s_i$, or the center of mass correction computed
from (3), a polynomial in $z$. Constancy of $\mathcal I$ removes all
nonzero frequencies in the total. Sum (4) with weights $a_i$. Its
nonlinear term still has finite support, while the force term at this
weight uses just $c u^L$ and the weight-zero motions (3). The force
from the acceleration of the primary is polynomial in $z$ because
$S_i=1$. The direct pair contributions together are

$$
2c u^L D\sum_{i<j}a_i a_j
\left((X_i-X_j)\cdot(X_i-X_j)\right)^{-1/2}.
$$

This uses the pair identity from the common-circle proof. The extra
$J$ terms cancel by skew symmetry. It follows that the sum inside this
derivative must be a polynomial in $z$.

Write the squared distances in (3) as $d_{ij}^2(1+q_{ij} z^2)$.
Comparison at all sufficiently high even degrees, cancelling the
nonzero binomial coefficients, gives

$$
\sum_{i<j}\frac{a_i a_j}{d_{ij}}q_{ij}^m=0
\qquad\text{for all sufficiently large }m.
$$

Again the nonzero distinct values give a Vandermonde system with
nonzero diagonal factors, using consecutive powers. Its positive group
weights forbid any nonzero $q_{ij}$. Thus all $l_i/\zeta_i$ agree.
Finally, angular momentum is vertical in our frame. In its weight-zero
series the coefficient of $z$ is

$$
\sum_i a_i l_i(-\mathrm i JY_i-Y_i)
=-e_+\sum_i a_i l_i/\zeta_i.
$$

This must vanish, so every $l_i=0$. This contradicts the choice of $p$.
The polynomial-in-time claim follows.

## Removing the vertical direction

All vertical Taylor coefficients vanish by induction. The vertical
coefficient of order zero vanishes, and if the preceding ones vanish,
the next solves $(D^2+1)w=0$ because every vertical forcing component
contains a vertical coordinate. Its only polynomial solution is zero.
Analyticity in the arc parameter gives exact planarity for small positive
$u$, contradicting any selected arc of nonplanar solutions. Therefore
every sequence under the stated hypotheses is eventually planar.

For three light bodies the [remaining planar argument](limiting-angles.md)
uses the polynomial-in-time claim to analyze speeds in the rotating frame.
