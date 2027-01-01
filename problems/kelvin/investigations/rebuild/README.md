# Reconstructing the comparison charts from edge data

This calculation starts from the labeled Weaire–Phelan complex, the welded center, the weighted ball of solutions and the scalar assumptions in the [material audit](../geometry/README.md). The comparison chart construction in [Jeong, paper 3 v2](https://hexagonmath.org/2612.02396v2), §2 and Appendix B, fixes the gauges of the boundary curves. The source data are those recorded in the [reference note](../../references/jeong.md). Only the stored numerical entries explicitly listed in this note enter the new bounds.

Throughout, $a,b,s_0,\omega,p$ are the locked coordinates at zero-based indices 0, 1, 2, 3 and 5 of `jet_qd4_hex`, read as exact sums of binary limbs. They denote two endpoint coordinates, a diagonal endpoint coordinate, the mirror tangent angle and the comparison pressure. Write $A=(0,b,a)$, $U=(s_0,s_0,s_0)$, $D=(0,1/2,1)$, $B=(a,0,b)$, $d=1-a$, $c=b-1/2$, $h=d-c$. The three edges considered below go from the midpoint of the 12 mirror to $A$, from $D$ to $A$ on mirror 24, and from $A$ to $U$ on the free edge 48. The parameter is in $[0,1]$. The labels count whole edges on the torus. All interval operations are outward, and all proof comparisons use integers or rational numbers.

## What this removes

The programs in this directory derive new lower metric tensors, density bounds and tip distances on all 2,400 prototype triangles. The input to this calculation has **no tabulated chart metrics, local matrices, curve speeds, corner radii or tip distances**. The reconstruction uses the geometry of a Plateau junction to recover its acceleration from curvature differences. Centering an integral of that acceleration fixes the tangent to the accuracy needed for the comparison.

The remaining local numerical hypothesis is containment of the welded Robin coefficients on **73 one-dimensional intervals**. These are the curved receiver on 12, the curved receiver on 24 and the $b$ and $2$ receivers on 48. They refer to the gauges and the regular intervals in the [pinned certificate](../../references/goal_b_coercivity_cert.json). Each interval is a two-sided range of a scalar function over a whole segment. The mirror relation and cyclic sum supply wider bounds for each of the 55 remaining receivers. Those derived ranges suffice here. The archived targets for those 55 are narrower and require separate tests. The [separate signed-edge proof](../robin/robin.pdf) verifies containment of all 128 regular ranges under scalar derivative and welding hypotheses. It starts from the two archived coefficient files and supplies the 73 inputs here. Additional scalar assumptions, including the actual solution, are listed below.

There are two different logical tests. In the primary test the inputs above give enclosures by inequalities, then integer elimination tests the resulting matrices. A second test compares the new bounds with fields withheld from the construction. Agreement in this second test is necessary for two enclosures of the same object. It cannot prove the accuracy of either enclosure.

### Replay the comparison

From the research root run

```sh
python3 -B investigations/rebuild/replay.py --control --challenge
```

This runs a control with the stored geometry, then builds a new input dictionary containing only the knots, incidence, comparison constants and 73 pairs of scalar endpoints. The reconstruction gets no speed columns, triangle metrics or other local geometric tables. The separate comparison after reconstruction checks the withheld fields. The [recorded run](../../results/rebuild.txt) includes the eight reflection sectors and 129 outer nodes. The `--mode local` option stops before integer elimination. The options `--flat-only` and `--with-speeds` are separate diagnostics and cannot be combined with `--challenge`. The final all-frequency implication also needs the [interpolation](../../proofs/zone.md) and [directional estimates](../../proofs/directions.md).

For the additional input-identity checks, run

```sh
python3 -B investigations/rebuild/replay.py --control --challenge \
  --surrogate references/s20v2_a15_rect48_y3reg_surrogate.json \
  --bulk references/c1_bulk_cert.json
```

These options supply the pinned [surrogate][surrogate] to `--surrogate` and the [bulk record][bulk] to `--bulk`. The first tests all six four-limb values including the angle reserved for the endpoint check. The second checks the two reported Hessian ceilings. Each file must match the digest in the archived certificate. These two options do not change the reconstruction or its transcript.

[surrogate]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json

### Remaining analytic inputs

Use the precise symmetry, common traces, stationarity, regularity, scalar area and projection bounds, and weighted displacement ball in the [material audit](../geometry/README.md). In particular that audit supplies the signed Jacobi formula, the comparison on every lift and the quantitative edge-density error used here. Use the chord-gauge tolerance and projected Hessian ceilings stated below. The $F_1,F_2$ values needed for the bulk charges are the rounded upper bounds $.149,.225$ on $d_{\rm tip}^{.36}|D^2\widetilde h|$ with $d_{\rm tip}$ clipped at .14. The pinned [bulk certificate][bulk] reports values below these in the two `d^.36_Hess` fields. Its rejection of two older mean-curvature derivative bounds is discussed separately in [Appendix A of the source][appa]. Neither rejected input is used.

This is a reduction of the geometric inputs to the conditional stability theorem. It leaves the existence and scalar enclosure proof for the material solution open to independent verification. It addresses the linearized Jacobi form on the fixed network. It gives no global area comparison or unconditional claim about all smooth foams.

## Two mirror branches

Use coordinates $(Y,Z)=(y,1-z)$ in the mirror plane $x=0$. The parameter gauges in §2 give

$$
 \gamma_{12}(t)=(bt,d+v(t)),\qquad
 \gamma_{24}(t)=(1/2+ct+u(t),dt+u(t)).
$$

Here $v(1)=0$ and $u(0)=u(1)=0$. Thus one affine component on each arc is known before solving any implicit graph problem. Let $\sigma_i$ denote the *center spatial speed* on the corresponding arc. The positive branches obey

$$
 v'=\sqrt{\sigma_{12}^2-b^2},\qquad
 d+u'=\frac{h+\sqrt{2\sigma_{24}^2-h^2}}2 .
$$

The first interval of 12 is allowed either sign, to cover a small derivative near the reflection axis. As a preliminary comparison, the optional speed-based route uses the 19 and 18 regular speed intervals of 12 and 24, respectively. The main argument below removes these remaining speed inputs. The two formulas follow by squaring the physical velocities. Choosing the square-root branches and filling in the three missing endpoint intervals need arguments.

In orthonormal graph coordinates write $w$ for the horizontal coordinate and $l$ for the second coordinate. Along 12 one has $l=bt$, $Z=1-\sqrt5 w$ and $\widetilde h_1(w,l)=2w$. Along 24 one has $l=ht/\sqrt3$, $Z=1-\sqrt2 w$ and $\widetilde h_2+\sqrt3 w+\sqrt2 l=\sqrt6/2$. The slope bounds give

$$
 |w'|\le z_i l',\qquad
 z_1=.11/(2-.11),\qquad
 z_2=(\sqrt2+.175)/(\sqrt3-.175).
$$

On 24 the bound from the other side also gives $Z'\ge\sqrt2(\sqrt2-.175)l'/(\sqrt3+.175)>h/2$. This selects the positive root.

On an endpoint interval of length .006 the projected distance from that endpoint is at most $.006\,l'\sqrt{1+z_i^2}<.003$. The endpoint is its nearest vertex by the locked positions. The distance is at least $l' x$, with $x$ the parameter difference to that endpoint. Differentiating the implicit equation twice and using the height Hessian bound gives

$$
 |Z''|\le
 \frac{\rho_i}{\lambda_i-\varepsilon_i}\,.23\,(1+z_i^2)(l')^2(l'x)^{-.36},
 \qquad
 (\rho_i,\lambda_i,\varepsilon_i)=(\sqrt5,2,.11),(\sqrt2,\sqrt3,.175).
$$

Integrate from 0 to .006 for an upper bound on oscillation. At $A$ the outgoing 12 tangent in physical coordinates is $(0,\cos\omega,\sin\omega)$, so $v'(1)=-b\tan\omega>.04b$ since $3<\omega<3.1$. The oscillation bound on the final interval is smaller. On all regular 12 intervals from .006 onward the speed lower bound exceeds $b$, so the derivative cannot change sign there. The three missing ranges now follow by enlarging the nearest regular range by the computed oscillation. The preliminary calculation tests the projected chord angle inequalities directly with these derivatives in the two pentagon frames.

To bound positions, integrate the derivative bounds from a known endpoint. On every parameter interval this gives upper and lower affine functions. Where both endpoints are available the code checks compatibility at every knot and uses one orientation for the entire interval. Taking the better value separately at the two ends and interpolating between them would require additional justification.

## Curvature on the free junction

Here we relate signed Robin weights to velocities. Write $G(t)$ for the center free junction, $v_0=|G'|$ and $d_0=U-A$. Use the weak chord-gauge tolerance

$$
 \big|d_0\cdot G'(t)-|d_0|^2\big|\le10^{-8}|d_0|^2.
$$

This can be used as a separate hypothesis. In [the published gauge][gauge] the unshifted free root lies on the exact chord coordinate. The shift is $gN_{20}/3$, where the height correction on the second free foot is $-2g/3$. Thus the tolerance follows, for example, from a bound on the derivative of the shift along the chord. For example if the height correction on that foot has projected gradient at most $10^{-9}$, its derivative along the curve is at most $10^{-9}|G'|$. Consequently $|d_0\cdot G'-|d_0|^2|\le 5\cdot10^{-10}|d_0||G'|$. The frame estimate below gives $|d_0\cdot T_0|>.46$ before choosing its sign. Division by $|G'|$ now forces that sign to be positive and gives $|G'|<.5$, proving the tolerance. The smallness of the height alone would be insufficient. The scalar $p$ is the pressure on the two twelve-faced chambers, and the corrected pressure $p_*$ differs from it by at most the ball radius.

Use center arclength $\ell$ and total length $L$. Put a star on quantities of the solution at the matching material point. Use cyclic normals $(n_b,n_2,n_c)$ with $n_c=-n_a$ as in Jeong. The labels $b$ and $a$ refer to the two different incident copies of the first pentagon. In this section the cyclic normals, conormals and curvature vector $k$ are those of the **solution**. Introduce the orthonormal frames

$$
 X=(1,2,3)/\sqrt{14},\quad Y=(1,-2,1)/\sqrt6,\quad Z=X\times Y=(4,1,-2)/\sqrt{21},
 \qquad X'=(n_b-n_c)/\sqrt3,\quad Y'=-n_2 .
$$

Here the primes on $X',Y'$ designate the true frame. The 120-degree condition gives $n_b=(\sqrt3X'+Y')/2$ and $n_c=(-\sqrt3X'+Y')/2$. Their reference normals are $\sqrt{.7}X+\sqrt{.3}Y$ and $-\sqrt{.7}X+\sqrt{.3}Y$. This uses the actual cyclic permutation of the second copy.

Let $\alpha=\sqrt{.525},\beta=\sqrt{.075},\gamma=\sqrt{.225},\delta=\sqrt{.175}$. The two angle bounds $\arctan(.111)$ imply, with $x=1-X\cdot X',y=1-Y\cdot Y',a_1=X\cdot Y',b_1=Y\cdot X'$,

$$
 \alpha x+\beta y+|\gamma b_1+\delta a_1|
 \le\alpha+\beta-(1+.111^2)^{-1/2}<.00456.
$$

Also $|a_1+b_1|\le2\sqrt{xy}\le(\alpha x+\beta y)/\sqrt{\alpha\beta}$ by expanding $(X-X')\cdot(Y-Y')$. Since $\delta<\sqrt{\alpha\beta}$, one gets $|b_1|\le .00456/(\gamma-\delta)<.082$, $|a_1|<.093$, $x<.0063$, $y<.0167$. The other two cross components along $Z$ have absolute values less than .113 and .183 by $2x$ and $2y$ respectively.

The true tangent has transverse norm at most $\sqrt{2(.00456)/\beta}$ relative to $Z$. The center and solution unit tangents differ by less than $2\cdot10^{-7}$ by the material comparison. Hence the positive chord-gauge direction forces $T_*=X'\times Y'$ and the bound $T_*\cdot d_0>.46$ follows by projecting $d_0$ on $Z$ and its complement. Here $(X'\times Y')\cdot Z=(1-x)(1-y)-a_1b_1>0$. In particular $|d_0|-10^{-8}\le v_0\le.5$ everywhere. These bounds include the two terminal segments where no regular speed input is available.

On the $b$ face from $A$ to $U$ the outward conormal is $n_b\times T_*$ because the positive planar cycle has the opposite orientation to the chosen normal. Thus it equals $(n_2-n_c)/\sqrt3$ and the sign in the cyclic convention is positive. The three normal curvatures in the conormal directions are $\kappa_i=h_i-k\cdot n_i$ with $h=(-p_*,0,p_*)$. Invert the cyclic difference $q_i^*=(\kappa_{i+1}-\kappa_{i-1})/\sqrt3$ on zero-sum triples. The result is

$$
 k=(q_2^*-2p_*/\sqrt3)X'+(q_b^*-q_a^*)Y'/\sqrt3 .
$$

The subscript $a$ on $q_a$ denotes the physical receiver. Its scalar Robin value is invariant under reversing the normal and the associated cyclic convention. The sign has already been incorporated in $n_c$.

### Centering the tangent derivative

Take a unit projected coordinate vector $e$ and subtract its component along $d_0$, obtaining $P$. Since $\int_0^L P\cdot T_0\,d\ell=P\cdot d_0=0$, we can recover the projected tangent by integrating **about its mean**. For the scalar $F=P\cdot T_*$ the identity is

$$
 F(\ell)-\frac1L\int_0^L F
 =\int_0^\ell\frac{r}{L} F'(r)\,dr
 -\int_\ell^L\frac{L-r}{L} F'(r)\,dr .
$$

The derivative is taken in the center arclength, so $F'\,d\ell=P\cdot k\,d\ell_*$. The weights on completed intervals next to a singular endpoint decay linearly there. This eliminates the need to resolve the unknown initial tangent very accurately.

Replace the three measures $q_i^*d\ell_*$ by $q_i^0d\ell$ and the pressure measure $p_*d\ell_*$ by $p\,d\ell$. In this step **retain the true frame** in the coefficients. The material estimate for edge densities gives planar $L^2$ error $L_e<10^{-5}$ on each recipient. The center length is below one, and its projection is no longer. Consequently the three integrated errors with both signed weights together cost at most $(1+2/\sqrt3)10^{-5}$, since the two integration subintervals are disjoint and the weights have modulus at most one. The pressure term costs at most $(2/\sqrt3)L[(1+e_0)r_0+p e_0]$ where $e_0=9\cdot10^{-8}$ and $r_0=4.503\cdot10^{-8}$ bound the curved derivative displacement and ball radius. Replacing the mean and the point value of the solution tangent by those of the center costs at most $4\cdot10^{-7}$. A total error $.00003$ suffices. The integrability needed for the identity follows from these bounds and the clipped center curvature bound.

For each regular segment intersect the box of three Robin ranges with the zero-sum plane. Linear functionals on this polygon achieve their extrema at intersections of two box planes. Evaluate all such vertices against the interval coefficients $P\cdot X'$ and $P\cdot Y'/\sqrt3$ bounded above. For center segment length $w$ and prefix length $l$ the full positive weight integrates to $w(l+w/2)/L$. For the negative weight use the suffix instead. On an unfinished segment allow the two parts to range independently from zero to their respective full integrals.

For a terminal segment the norm of the scalar integrand is bounded by $H+C r^{-.36}$ in distance $r$ to that endpoint, with $H=2p|P\cdot X'|/\sqrt3$ and $C=.27(|P\cdot X'|+2|P\cdot Y'|/\sqrt3)$. Bound an unfinished integral by the full absolute integral. For a completed terminal use $(Hw^2/2+Cw^{1.64}/1.64)/L$. Finally recover $e\cdot G'$ by adding $e\cdot d_0$ to $v_0 P\cdot T_0$ with absolute error $10^{-8}$ from the gauge. All six components on the three projected copies are treated separately.

## Removing the speed table

The input can be narrowed further by using the true tangent turning law on the mirrors. Retain only the 19 curved 12 intervals and 18 each for curved 24, $b$ and $2$ on 48. These are 73 scalar intervals for the signed $q^0$ values on the regular center segments. The other receivers follow from $q_{\rm flat}^0=-2q_{\rm curved}^0$ or $q_a^0=-q_b^0-q_2^0$ at a free junction. The subsequent calculations need no assumption on any tabulated speed.

First, on 48 start with the global interval $[|d_0|-10^{-8},.5]$ derived above. Apply the mean-tangent bound in two mutually perpendicular unit directions perpendicular to $d_0$. For $d_0=(x,y,z)$ the code normalizes $(z,0,-x)$ and $(-xy,x^2+z^2,-yz)$. If the resulting components of the center unit tangent are $a,b$, its spatial speed is in

$$
 \frac{(1\pm10^{-8})|d_0|}{\sqrt{1-a^2-b^2}}.
$$

Intersect with the preceding intervals twice. This is finite interval refinement, with validity by induction and no convergence assumption.

On the mirror plane use the right-handed coordinate diagram $(Y,Z)=(y,1-z)$ as an oriented two-dimensional coordinate system. Let $T$ denote the unit tangent in the increasing parameter. For 12 the flat outward conormal in this diagram is $(-T_Z,T_Y)$, since the quarter face is below this arm. The first curved normal points from the twelve-faced chamber to the barrel at positive $x$. At the balanced mirror this normal has $x$ component $1/2$, and the cyclic second normal is its negative reflection. The cyclic conormal sign on the flat film is negative, as seen at the midpoint where the first normal has positive physical $z$ component. Consequently the solution curvature vector has flat conormal component $2p_*/\sqrt3-q^*_{\rm flat}$. On 24 the conormal is $(T_Z,-T_Y)$, and the corresponding component is $-q^*_{\rm flat}$ since both curved films have zero pressure jump.

On 12 set $F=T_Z$. On 24 set $F=(T_Y+T_Z)/\sqrt2$. The normal-curvature identities now give a scalar primitive whose difference from the center tangent component is bounded uniformly,

$$
 \widetilde F(t)=F_0(0)+\lambda\int_0^t \big(P-q_{\rm flat}^0(r)\big)\,dr,\qquad
 |F_0(t)-\widetilde F(t)|<.000015,
$$

where $(\lambda,P)=(b,2p/\sqrt3)$ or $(h/\sqrt2,0)$ respectively. Indeed $dF_*$ is the flat conormal curvature times the differential of $Y_*$ on 12 and of $(Z_*-Y_*)/\sqrt2$ on 24. Replace the edge measure as in the free curve argument, then replace the tangent coefficient by its center value. The first error is at most $10^{-5}$. For the second, use the tangent error times the integral of $|q_{\rm flat}^0|$ in center arclength. Each mirror has length below one from the simple implicit slope estimates. Integrating the clipped bound $.27\min(.14,\ell,L-\ell)^{-.36}$ gives an integral below one. Pressure and displacement errors and the two endpoint tangent errors fit in a further $3\cdot10^{-6}$. Finally the two affine center coordinates have derivatives exactly $\lambda$. This explains why the integrals in this display are with respect to the parameter, with **no unknown speed factor**.

For 12 the initial tangent component is zero by symmetry. The regular primitives are increasing. Invert $v'=bF_0/\sqrt{1-F_0^2}$. The final interval uses the exact endpoint angle and the Hessian oscillation estimate above. For 24 the initial tangent is $(-1,\sqrt2)/\sqrt3$ at $D$, so $F_0(0)=(\sqrt2-1)/\sqrt6$. Each terminal primitive is bounded using the affine speed lower bound $\lambda$, which gives $|q_{\rm flat}^0|\le .27(\lambda x)^{-.36}$ at parameter distance $x$ to that endpoint. The proxy range, including the error, is inside $(0,.45)$. The derivative $u'$ is given by

$$
 f(F_0)=\frac h2\left(1+\frac{F_0}{\sqrt{1-F_0^2}}\right)-d .
$$

On the proven range $|f'|<1/2$. Because $u$ has zero endpoint values, $f(F_0)$ has zero parameter mean. Center the derivative of $f(\widetilde F)$ on $[0,1]$ as before, with derivative

$$
 \frac{h\lambda}{2(1-\widetilde F^2)^{3/2}}(-q_{\rm flat}^0).
$$

Taking the value and the mean costs at most $.000015$ in total. Intersect each terminal value with the adjacent regular derivative range enlarged by the Hessian oscillation. The speed bounds used for regular charges are now consequences of these derivative intervals.

## Parameter triangles

In each projected square write the left and right boundaries as $L(t),R(t)$, and write $T(s)$ for the top boundary minus its chord. The straight bottom removes the other correction. The map and its two columns are

$$
 \Phi=(1-s)L+sR+tT,\qquad
 U=R-L+tT',\qquad V=(1-s)L'+sR'+T .
$$

The two occurrences of the free edge on the upper sides are traversed backwards. The left side on F1 goes from $B$ to $U$ after cyclic permutation of the physical junction. On F2 the left side is a straight symmetry axis. All coordinates here are normalized Euclidean projections. The known endpoints fix the integration constants, except for the midpoint of 12 which is recovered by integrating from $A$.

For the planar quarter this simplifies to

$$
 \Phi(s,t)=\big(s(1/2+ct+u(t)),\ t(d+v(s))+su(t)\big).
$$

The first coordinate increases in $s$ and its factor decreases in $t$. At constant first coordinate, the second increases because the determinant is positive. This proves global injectivity on the quarter. On the pentagons the symmetry half has simple boundary from the star-kernel argument in the material audit. Its straight cut along the symmetry axis lies inside the face since it passes through the star center. Reflection and the listed endpoints identify the positive half. Positive determinant then gives a bijection by degree, with bi-Lipschitz charts by compactness and local invertibility.

On each cell, the affine envelopes for position and constant envelopes for the boundary derivatives give affine upper and lower bounds for each component of $U$ in $t$ and of $V$ in $s$. The individual bounds may be combined independently. For the flat formula the code directly retains the separate four scalar choices for $u,v,u',v'$. For positions, the bounds are bilinear on each cell. Their corner extrema give a rectangle containing the image. Distances to all projected tips are bounded by exact distances to that rectangle and its corners.

### Area and metric

Let $J_P=\det(U,V)$, and $G_P=\operatorname{Gram}(V,-U)/J_P$. Before the graph lift $G_P$ has determinant one. On a graph of slope at most $\varepsilon$, put $z\ge\sqrt{1+\varepsilon^2}$. Then

$$
 J_P\le J\le zJ_P,\qquad G\ge G_P/z.
$$

These follow from the two singular values of the lift from the plane, one and $\sqrt{1+|\nabla\widetilde h|^2}$. Thus no slope values at individual anchors are used.

The code proposes a lower triangular matrix $L$ with positive diagonal by taking a dyadic Cholesky approximation at a mean pair of tangent columns. For $A=LL^T$ the quantity to bound above is

$$
 \operatorname{tr}(L^{-1}G_P L^{-T})
 =\frac{A_{11}|U|^2+2A_{12}U\cdot V+A_{22}|V|^2}{(\det A) J_P}.
$$

To test an upper bound $\tau$ subtract $\tau(\det A)J_P$ from the numerator. This difference is convex separately in the columns. Hence it suffices to test each endpoint choice of the affine envelopes. For fixed choices the numerator is quadratic in the two parameters and the determinant is bilinear. The difference is convex on horizontal and vertical lines, so its maximum on a right triangle occurs at a vertex or on the shared diagonal. Test the three vertex ratios and the ratio of the polarized coefficients between the two diagonal endpoints. These are exactly the three endpoint tests and the remaining middle Bernstein test on the diagonal. Every determinant coefficient is required positive. The same vertex and diagonal coefficients bound $J_P$ itself. The lower factor for $G\ge\ell LL^T$ is certified by

$$
 0<(\ell z)^2<1/\det A,\qquad
 \tau\ell z\le(\ell z)^2+1/\det A .
$$

Indeed the determinant of the normalized tensor is $1/\det A$. These two inequalities put $\ell z$ below its smaller eigenvalue.

### A density approximation for chamber fluxes

For the six quadratic Bernstein functions of a parameter triangle let $b_{ij}=b_{ji}$ use one representative $i\le j$, with $b_{ii}=\mu_i^2$, $b_{ij}=2\mu_i\mu_j$ for distinct barycentric coordinates. The code encloses the determinant coefficient of each synthetic column pair, then takes an upper hull after multiplication by $z$ and a lower hull in the plane. This gives pointwise bounding polynomials for $J$ with coefficients $l_{ij},h_{ij}$. The actual density need not be a polynomial. At each point its determinant is between the extremal determinants of the endpoint choices by separate affinity in the columns. The positive Bernstein functions preserve the bounds.

Approximate $J$ by $f=\sum f_i\mu_i$ where $f_i=(l_{ii}+h_{ii})/2$. For a parameter triangle of area $a_K$ define

$$
 \delta_{ij}=\max\{|l_{ij}-(f_i+f_j)/2|,\ |h_{ij}-(f_i+f_j)/2|\}.
$$

Then $(J-f)^2\le\sum b_{ij}\delta_{ij}^2$ by Jensen. Each $b_{ij}$ has integral $a_K/6$. The contributions to the two chamber sums for $\Gamma,D$ in the [comparison](../../proofs/double.md) become

$$
 \frac{a_K}{12J_-}\left[\left(\sum_i f_i\right)^2+\sum_i f_i^2\right],
 \qquad\frac{a_K}{6J_-}\sum_{i\le j}\delta_{ij}^2 .
$$

The first integrates $f^2$ exactly. The flux coefficient of the edge mean opposite vertex $i$ is $\int f(1-2\mu_i)=a_K(\sum_j f_j-f_i)/6$. Thus the three incident coefficients may differ. Keep the actual interpolation factor and the two chamber sums for the weighted Cauchy inequality before charging a phase-independent pressure price.

## From the new intervals to the spectral test

**Corner cells.** The largest new corner radius can exceed the .00651 budget of the earlier local test. A radius of .007 works with the same bulk charges. To see this, retain the radial estimate in the [material audit](../geometry/README.md), Section 5. The opening ratio is bounded by $(1.57+.10)/(1.57-.10)<1.14$ and the energy distortion by that ratio divided by $(1-.10^2/2)^2$, below 1.15. For the bulk term use $a=.007$, $b=.085$, $z=1.016$, $\delta=.35$, $p=1.28$ and

$$
 I=a^p/p,\qquad L=I(2.5+1/p-.5+a^2(2.5)/(b^2-a^2)).
$$

Here $\log(b/a)<2.5$. The counts for gradient and annular mass are at most

$$
 1.15 z^2(.23)^2(1+1/\delta)L < .001,
 \qquad 1.14 z(.23)^2 2(1+\delta)I/(b^2-a^2) < .032 .
$$

The power of $z$ in the first expression pays one area conversion and one planar gradient-energy conversion. For every tip use the radius .007. The annulus never meets its own designated corner cell. Charging other cells in a disk also for the ordinary potential can only weaken the comparison. The data check enforces at most one active disk per cell. As in the earlier proof, on artificial cuts reaching a tip the estimates can be applied on the complete face before summing the charges.

**Bulk on the other cells.** Use the [project's singular-trace argument](../../proofs/double.md) on the newly reconstructed metric intervals. Away from corner cells the negative potential is bounded by $B_f^2d_{\rm tip}^{-.72}$, plus the annular charge where applicable. Take $B_f=.149,.225$ on the two curved chart types. To make the comparison with the uniform $.23$ ceiling transparent, keep its Young parameter and decrease the potential by the corresponding difference of squares times the outward upper power. Increase the remaining gradient budget by precisely the released amount. All later inequalities are unchanged. The flat chart has zero bulk curvature.

**Flux.** Write $k$ for the largest interpolation-error ratio and $\mathcal R$ for the remaining gradient budget. The affine pressure weights above and the chamber incidence count give the same flux inequality as in [the axial proof](../../proofs/axis.md) with the recomputed constants,

$$
 \|C_h v\|\le\|C_*u\|+\sqrt{\Gamma k\,\mathcal R}
 +\left[(1+j)\sqrt{D}+j\sqrt\Gamma\right]\sqrt{M_0}.
$$

Indeed the three differences are $f(v-u)$, $(f-J)u$ and $(J-J_*)u$. The two new chamber sums bound the first two by Cauchy–Schwarz using the pointwise mass lower bound. For the last term, $\sqrt{2\max_b\int_{\partial b}J}\le\sqrt\Gamma+\sqrt D$ by the triangle inequality, with the notation $\int_{\partial b} J$ standing for the corresponding chart integrals. In particular, the old coarse simplification $\Gamma<11$ need not hold. Use the values actually checked rather than rounding the flux coefficients individually to old thresholds.

For a finite penalty $P$, solution price $p$, mass loss $d$ and residual loss $f_0$, the check is

$$
 1/p+\left[(1+j)\sqrt D+j\sqrt\Gamma\right]^2/d+\Gamma k/f_0<1/P .
$$

Use $f_0=1/2$ in the priced blocks. Blocks with zero pressure dimension have no price or loss. At shift $\lambda$ the available positive mass coefficient is at least
$(\lambda/(1+.001\lambda/(1-f_0))-d-e_m)/(1+j)$.
The reserve $r_g$ contributes $(r_g-e_g)/(1+g_d)$ to the gradient coefficient. The comparison uses only the conservative bridge constants verified by the material audit. The outer shift can give a negative result at the smallest nodes. There use the signed conversion by $1-j$ and the common bound $\lambda-.037$ as in [zone.md](../../proofs/zone.md).

**Matrix consumer.** The following are exactly the inputs to [directions.md](../../proofs/directions.md), equations (5) and (Z). The last row uses the two endpoint forms before interpolation. The four primitive rows cover all eight reflection characters. Odd means odd under a coordinate reflection acting on the oriented scalar field.

| Comparison | Reserve | Shift | Finite price | True price | Mass loss |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two odd | .52 | 1.200 | .5 | 0 | 0 |
| All even | .52 | 1.460 | .5 | .55 | .055 |
| One odd | .00002 | 2.775 | .65 | .70 | .102 |
| Three odd | .00002 | 3.450 | .5 | 0 | 0 |
| Outer region | .00002 | 0 and .480 | .5 | .58 | .035 |

Each new local pressure coefficient is inserted before eliminating the 1,160 interior variables. The integer lower-matrix construction and protected Schur steps are the project implementations in [double.py](../../proofs/double.py), [pivots.cpp](../../proofs/pivots.cpp), [grid.py](../../proofs/grid.py) and [hermitian.cpp](../../proofs/hermitian.cpp). The arguments on the continuous parameter boxes require the pre-existing [outer](../../proofs/zone.md) and [directional](../../proofs/directions.md) proofs. The directional argument uses the translation cancellation from [acoustic.md](../../proofs/acoustic.md) and geometric moments from [axis.md](../../proofs/axis.md). The other finite comparisons in those notes are not assumed.

## Independent checks of the orientation

The two endpoint unit tangents, obtained directly from the held-out corner frame in the [center definition][frames], give a test of the signed acceleration law. For each fixed direction $P=X,Y$, integrate $P\cdot k$ over the whole junction, using both full terminal costs and the material error bound. This tests the net turning vector directly and does not use centering. The locked $Y$ increment lies in $[.0900516,.0900517]$, and the signed edge reconstruction gives an interval contained in $[.05150,.12500]$. Negating all three Robin weights at once puts the $Y$ increment inside $[-.13697,-.04057]$, disjoint from the locked one. For both signs the integral uses the broad speed bounds $[|d_0|-10^{-8},.5]$ derived before integrating any signed coefficients. This avoids reusing the speeds inferred under one of the sign hypotheses. This discriminates an overall sign error that the cyclic zero-sum test cannot detect.

The optional held-out comparison checks the 128 speed and coefficient intervals, every tip-distance list and the 2,400 local metrics. For the density and speed tests it requires intersection. For two lower tensors $A,B$ at the same triangle it requires $A-(\det A)B\ge0$ by the determinant-one identity, as in the material audit. One source lower bound need not dominate the other.

[bulk]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_bulk_cert.json
[appa]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/appendix_a_goal_a_details.tex
[frames]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_curves_and_traces.py#L313-L346

[gauge]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/02_goal_a_existence.tex#L109-L166
