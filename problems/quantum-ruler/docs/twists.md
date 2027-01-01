# A four-spin test with unknown anisotropy direction

## Why repeat the calculation?

The isotropic BPCB ladder misses a measured splitting of the triplet. [Blosser et al.](https://arxiv.org/pdf/1908.00724) discuss three plausible leg anisotropies. Their Fig. 2 is a **zero-field measurement at 0.35 K**. Their Eqs. 11–12 specify a fitted example of superexchange with a Dzyaloshinskii–Moriya term and its symmetric partner. It has opposite twists on the two legs, uniform on each leg. The neutron study leaves the direction undetermined. The calculation here allows every such direction. It does not claim the fit selects this mechanism over the other two, nor does it combine the different published exchange boxes into one fit.

For translation-invariant limits of periodic Gibbs states at temperatures up to 0.35 K, including the invariant zero-temperature limit, the fitted model requires genuine entanglement of each four-spin plaquette, for a uniform Zeeman vector of magnitude at most 10.2974676 K. The interval includes the test fields from zero to 7 T if $g\le2.19$. At 7 T the margin against unmodeled interactions is small. No assumption of axial symmetry is used for this lower bound. We do not apply an axial upper bound to the tilted model.

## The witness is a difference of Hamiltonians

All energies below are divided by Boltzmann's constant. Take $z$ along the twist axis. On a directed leg bond let
$$
L(u,v,w)=u(S_i^x S_j^x+S_i^y S_j^y)+v S_i^z S_j^z+
w(S_i^x S_j^y-S_i^y S_j^x).
$$
Use physical leg interaction $L(j-q,j+q,\pm D)$, isotropic rungs $r\,{\bf S}_i\cdot{\bf S}_j$ and site term $-{\bf h}\cdot{\bf S}_i$. The model has $q=D^2/(4j)$. We enlarge its fitted rectangle to an affine box
$$
3.54\le j\le3.56,\quad 1.42\le D\le1.46,\quad
0.141\le q\le0.151,\quad 12.76\le r\le12.78 .
$$
The end values of $D^2/(4j)$ lie inside the stated $q$ interval. The signs of $D$ are opposite on the two legs.

Choose a different **test** operator. Use rung coefficient $R=10.62$, leg strength $J=3.30$ and angle $\alpha$ defined by $\tan(\alpha/2)=4/25$. The leg bond is $L(J\cos\alpha,J,\pm J\sin\alpha)$, a rotated scalar product. Give the test field the direction of $\mathbf h$ and magnitude $h=\max(0,|\mathbf h|-1.65)$. It is at most 8.648. The test operator on two rungs has the same factors of one half for rung and field terms as in [the isotropic proof](plaquettes.md). Divide by two for its value per spin.

Let $H_0=H_{\rm physical}-H_{\rm test}$. In the physical Gibbs state with temperature $T$, the mean test energy per spin satisfies
$$
U_{\rm test}\le F_{\rm physical}(T)-F_0(T)\le t-F_0(0.35).
$$
For the first inequality the physical state competes in the reference problem and entropy cancels. For the second, the reference free energy is nonincreasing in temperature. The spin-averaged [integer trial](../quantum_ruler/data/field.json) has no mean spin or antisymmetric exchange and a scalar correlation tensor. Dropping its entropy gives
$$t=-0.12246293(j-q/3)-0.35721628 r.$$
Use this comparison in the bulk limit. An extra term changes the upper bound by at most its trial expectation minus its actual expectation per spin.

This choice permits a short comparison calculation. The physical Gibbs state need not resemble a state on three rungs. Concavity of free energy bounds $F_0$ from below by an open **three-rung** calculation with both leg links on each leg multiplied by $3/2$. Average the product tilings over translations as in [the thermal argument](thermal.md). The comparison field has magnitude at most 1.65. By rotations about the twist axis and time reversal, it suffices to consider the first quadrant in the $xz$ plane. Enclose it in the reflected tangent polygon described in [the small-cluster proof](plaquettes.md) with 12 intervals per quadrant. The reference free energy is concave in the field vector and in the four coefficients of the box. Hence 16 corners times 12 field vertices suffice to prove
$$U_{\rm test}\le -4.115\ {\rm K\ per\ spin}.$$

## Why a biseparable four-spin state cannot reach it

Write $c_0=0.987\le\cos(\alpha/2)$ and $s_0=0.158\ge\sin(\alpha/2)$. First consider a product of two rungs. On each rung write $\mathbf M_i$ for the sum of its spin means and $\mathbf D_i$ for their difference. Let $\mathbf M$ be the sum over the four sites. As in [the pair argument](plaquettes.md), $C_i$ are the two pure rung concurrences, $c=(C_1+C_2)/2$, $t'=1-c$.

Rotate the two ends of each leg bond in opposite directions by half its twist so that each leg exchange is an ordinary dot product of rotated means. After completing squares, the leg contribution is at least
$$
-\frac J2(1-c^2)+\frac J4|\mathbf V|^2,
$$
where $\mathbf V$ is the sum of the four rotated means. The half-rotations leave their axial components unchanged and multiply the sum of the transverse components by $\cos(\alpha/2)$, with an extra transverse term from the rotated differences. The latter has norm at most $s_0(|\mathbf D_1|+|\mathbf D_2|)$. Since $|\mathbf D_i|\le\sqrt{1-C_i^2}$, concavity yields
$$|\mathbf V|\ge c_0|\mathbf M|-2s_0\sqrt{2t'-t'^2}.$$
For any $y\ge0$ use $|\mathbf V|^2\ge2y|\mathbf V|-y^2$. For $a>0$ bound the square root by $(a+(2t'-t'^2)/a)/2$. Use the linear pair witness on both rungs with $x=(h-Jyc_0)/R$ in $[0,1]$. The terms linear in magnetization have nonnegative sum because the field projection is at most the norm. This gives the following bound on the two-rung operator, **before dividing by two**:
$$
 -\frac{3R}{4}-\frac{Jy^2}{4}-\frac{Jy s_0a}{2}
 +\left[\frac R2(1-x^2)-J-\frac{Jy s_0}{a}\right]t'
 +\left[\frac J2+\frac{Jy s_0}{2a}\right]t'^2.
$$
Minimize the quadratic on the positive half-line and take the best of the listed rational choices in [twists.py](../quantum_ruler/twists.py).

For a product of the two legs use the pair inequality on the rotated leg pairs. The projection of each pair magnetization changes by at most $s_0$ when one end is rotated through $\alpha$ because the mean length is at most one half. The untwisted rung products contribute at least $R|\mathbf M|^2/8-R(1-c^2)/4$ with $c$ now the mean leg concurrence. Completing squares in $c$ and the field projection gives
$$
 -J/2-Jx^2-2Jxs_0-R/4-J^2(1-x^2)^2/R-(h-2Jx)^2/(2R)
$$
for any $0\le x\le1$. For a product of the diagonals drop each leg bond to $-J/4$ and keep the same magnetization estimate on the rungs. The result is $-J/2-R/4-h^2/(2R)$.

For the four one-spin cuts use the spin at the left end of the first leg as the separated spin. Reversing the ladder or swapping legs reverses the DM signs. Complex conjugation restores them when the field lies in the $xz$ plane. These operations relate all four cuts and preserve the minima. At field magnitude 8.648 bound the separated spin's unit Bloch vector by $(r_u x,r_u y,z_u)$, where $(r_u,z_u)$ and $(x,y)$ independently range over the tangent polygons with eight intervals per quadrant. Include both signs of $z_u$ and both independent signs of $x,y$. A unit sphere is in the convex hull of these points by expanding its polar and azimuthal coordinates separately. The sign of $r_u$ can be absorbed into $x,y$. The trimer operator is affine separately in the Bloch vector and in the field. Taking the same polygon construction for the field and using the quadrant symmetries gives 4,096 small matrix checks. The floor per spin is −4.025. The unrestricted four-site comparison uses a finer field polygon of 16 intervals and gives −4.50. In each case the minimum on the restricted class is even and concave in the field at fixed orientation. The bounds thus hold at smaller fields as well.

Combining the minima with the test-energy upper bound gives a positive [four-spin weight](plaquettes.md) throughout the stated field interval. Positivity follows at the worst endpoint. The values at smaller fields use their own field ceilings. In the uniform model all plaquettes are equivalent. An extra interaction with known trial-minus-actual debit can be charged in `twists --other` in kelvin per spin. If that debit breaks translation symmetry or a ground-state selection breaks it, one retains a bound on the mean of the individual four-spin weights and the fraction of genuinely entangled plaquettes. When directions vary between ladders, the test operators can differ. A claim about a pooled density matrix needs a common test in a single frame. Interactions with other ladders require bounds on their **total** contribution. Neither a fitted splitting nor a single measured interladder exchange supplies such a bound.

## Numerical check

Run `python -m tools.verify twists`. [The checker](../tools/twists.py) represents a complex Hermitian matrix by the real symmetric matrix with blocks $(A,-B;B,A)$ for real and imaginary parts $A,B$. This repeats eigenvalues twice. Each basic spin operator multiplied by four has integer entries and absolute row sums at most two. Round each coefficient divided by four to a multiple of $2^{-23}$ and debit at most $2^{-23}$ per term in operator norm. For the small matrices, certify positive definiteness after this debit by exact leading minors.

The pressure calculation uses the full realified 128-dimensional matrix. A numerical eigensystem proposes integer eigenvectors on the $2^{-24}$ grid and eigenvalues on the $2^{-23}$ grid. The integer Gram residual bounds the smallest singular value by 0.99 from below. The [polar-decomposition residual proof](numerics.md) gives simultaneous lower bounds on all eigenvalues. With the code's amplitude checks the absolute Gram row sum before normalization is at most $(128^2+1)2^{48}$ and a residual entry at most $129\cdot32\cdot2^{47}$. The residuals are rounded upwards after division by 256 and capped at $2^{24}$ before squaring. The 128 by 128 sum of squares then fits in signed 64 bits. Bound the shifted exponential sum upwards, divide by two to remove the spectral doubling and undo the shift. The verification does not depend on accuracy of a floating solver.
