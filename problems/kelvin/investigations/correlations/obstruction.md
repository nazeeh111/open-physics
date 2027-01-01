# A ball passes every homogeneous linear cut test and fails a finite partition test

The normalized overlap of a ball of radius \(R\) with its translate is
\[
 C_R(r)=
 \begin{cases}
  1-3r/(4R)+r^3/(16R^3),&0\le r\le2R,\\
  0,&r>2R.
 \end{cases}
\]
This follows by adding the volumes of two spherical caps.
Let \(d_R=1-C_R\). A random partition of a set of points gives a matrix
of probabilities of different labels, called a random multicut here.
We use no volume, perimeter, or stationarity assumption on that partition.

**Finite separation.** On a specified set of **3,079 coplanar points**,
the numbers \(d_R(|x-y|)\) cannot be the pair probabilities of a random
multicut. With **6,805 points**, every such multicut differs from these
numbers by more than \(1/210000\) on some pair.

The proof also gives a local geometric consequence. If all labels have
diameter at most \(2R\), and the isotropic disagreement of a stationary
partition has a second-order expansion
\(d(r)=c_1 r-c_2 r^2+o(r^2)\), then
\[
             c_2\ \ge\ \frac3{224 R^2}.
 \tag{1}
\]
A cubic correction such as \(d_R\) has zero quadratic coefficient.
The quadratic order in (1) is attained by the randomly translated and
rotated cubic grid. The coefficient here need not be optimal.

## Why familiar relaxations see the ball

The kernel \(C_R\) is positive definite because it is the normalized
Gram matrix of translated ball indicators. It has integral \(|B_R|\)
over three-dimensional displacement space. For any finite sample
\(x_1,\ldots,x_N\), put \(S_z=\{i:x_i\in z+B_R\}\). Then
\[
 d_R(|x_i-x_j|)=\frac1{2|B_R|}
       \int_{\mathbb R^3}
       |{\bf1}_{i\in S_z}-{\bf1}_{j\in S_z}|\,dz .
\]
Thus **all** homogeneous linear inequalities valid on cuts, including metric
and hypermetric inequalities, hold. More generally put
\(w_S=|\{z:S_z=S\}|/|B_R|\) for each nonempty subset \(S\).
These nonnegative weights satisfy
\(\sum_{S\ni i}w_S=1\), and for every nonempty \(A\),
\[
 \sum_{S\supseteq A}w_S
 = \frac{|\bigcap_{i\in A}(x_i+B_R)|}{|B_R|}.
\]
In a random partition the corresponding \(w_S\) would be the probabilities
that \(S\) is a block. The equations for one block simultaneously pass
at every order as a fractional cover. The following test uses the
requirement that the blocks in a realization are disjoint and cover
all points.

## A hexagonal test for arbitrary labelings

Use a regular hexagon of side \(ns\), triangulated into \(6n^2\)
equilateral triangles of side \(s\), where \(n\ge2\). Add the centroid
of every elementary triangle. For each elementary triangle with
vertices \(Y_1,Y_2,Y_3\), put \(G=(Y_1+Y_2+Y_3)/3\) and
\(X_i=3G-2Y_i\). These reflected points are the vertices opposite
the three edges in the adjacent triangles. Add the ones lying outside
the hexagon. The total number of points is
\[
    3n(n+1)+1+6n^2+6n=9n^2+9n+1.
\]

For a deterministic labeling write \(D(P,Q)={\bf1}_{u(P)\ne u(Q)}\).
Use the nonnegative triangle surplus
\(\Delta(P,Q,T)=D(P,Q)+D(Q,T)-D(P,T)\).
Form the following sum.

1. For every unordered pair of original boundary vertices making an
   angle at least \(120^\circ\) at the center of the hexagon, add
   \(1-D(P,Q)\).
2. For each elementary triangle add
   \(\Delta(X_j,Y_i,X_k)\) for each of its vertices, **counting an
   identical midpoint test only once**. Here \(\{i,j,k\}=\{1,2,3\}\).
3. For each triangle and each vertex add \(\Delta(X_i,G,Y_i)\).

**Lemma.** The sum is at least one for every labeling.

If any pair in step 1 has a common label, the assertion holds. Otherwise
all boundary occurrences of a label lie in an arc of angular length
strictly less than \(120^\circ\). To see this, unwrap angles about one
occurrence into \((-120^\circ,120^\circ)\). A span of at least
\(120^\circ\) would give a forbidden pair of extreme angles.

Represent each boundary label by a unit vector at the midpoint of its
arc, and every other label by an arbitrary unit vector. The vectors
may be perturbed by arbitrarily little to avoid any antipodal pair.
Interpolate these vectors affinely across the triangulation. Along the
boundary each vertex vector makes angle less than \(60^\circ\) from
its radial direction before perturbation. Consecutive boundary rays
differ by at most \(2\arcsin(1/(\sqrt3 n))\), which is less than
\(34^\circ\) for \(n\ge2\). On each edge use its two rays' mean unit
direction. Both interpolated endpoint vectors and both vertex position
vectors have positive projection on that direction, even after small
perturbations. Straight-line homotopy to the original boundary position
map avoids zero along the entire edge. The interpolated map therefore
has winding number one on the boundary and vanishes somewhere inside.
An elementary triangle containing a zero must have three different
labels, because the segment between any two chosen unit vectors avoids
the origin.

For such a triangle at least one of its six collinear tests must have
positive surplus, by the [six-chord argument](multicut.md#six-chords-control-three-different-labels).
Indeed each middle label must agree with one of the two end labels if
the test passes. The three midpoint tests would require the \(X\) labels
to be a cyclic permutation of the \(Y\) labels. No label for \(G\)
can then pass the remaining three tests. This proves the lemma.

## Evaluating the test

The deterministic lemma holds in expectation. For pair data depending
only on distance, the total expected contribution in steps 2 and 3 is
\[
 \begin{aligned}
 \mathcal B_n(d,s)={}&
  (9n^2+9n-3)\big[2d(s)-d(2s)\big]\\
  &+18n^2\big[d(s/\sqrt3)+d(2s/\sqrt3)-d(\sqrt3 s)\big].
 \end{aligned}
 \tag{2}
\]
In step 2 the directions of the midpoint tests are the three lattice
directions at every vertex except the six corners, where only two occur.
There are \(3(3n(n+1)+1)-6\) distinct midpoint tests. The distances in
step 3 follow from \(|Y_i-G|=s/\sqrt3\).

Take \(s=4R/(3n)\). All pairs in step 1 have distance at least
\(2R\), since the hexagon's inradius is \(\sqrt3 ns/2\), and two
points outside this disk separated by angle at least \(120^\circ\)
are at distance at least \(\sqrt3\) times that inradius. The first
contribution is therefore zero for \(d_R\). Its cubic terms give
\[
 \mathcal B_n(d_R,s)=
 \frac8n\left(1+\frac2{\sqrt3}\right)+\frac8{n^2}-\frac8{3n^3}.
 \tag{3}
\]
This is less than \(0.982\) at \(n=18\). At \(n=27\) it is less
than \(0.650\). If each pair differs from \(d_R\) by at most \(\delta\),
the expectation can increase by at most
\[
 [18n^2+3(9n^2+9n-3+18n^2)]\,\delta
\]
using \(\binom{6n}{2}<18n^2\) boundary pairs. At \(n=27\) even
\(\delta=1/210000\) leaves a strict violation, proving the claimed
uniform separation. These are sufficient sizes with no minimality claim.

To prove (1), take \(s=4R'/(3n)\) with \(R'>R\) and let \(n\) tend
to infinity. The diameter assumption makes step 1 vanish. Rotation
averaging is permissible even for an anisotropic stationary partition.
The two brackets in (2) are \(2c_2s^2+o(s^2)\) and
\(4c_2s^2/3+o(s^2)\). Their weighted sum must be at least one, so
\(42(4R'/3)^2 c_2\ge1\). Send \(R'\) down to \(R\).
For a cubic grid of side \(\ell\), the same-label probability at
displacement \(v\) is \(\prod_i(1-|v_i|/\ell)_+\). Spherical averaging
gives \(d(r)=3r/(2\ell)-2r^2/(\pi\ell^2)+r^3/(4\pi\ell^3)\)
for \(r\le\ell\), confirming the quadratic order.

Kelvin's unrestricted problem allows unbounded cell diameters. The
finite separating inequality always applies, with the boundary term
retained. The diameter corollary alone gives no universal perimeter
constant for that larger class.
