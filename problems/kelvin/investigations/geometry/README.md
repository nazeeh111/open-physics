# From a small material solution to the geometric estimates for every wavelength

## Result and limits

This is a conditional reduction for the Weaire–Phelan comparison on the cube of side two. The new estimates use a disk inside each projected face to bound displacement, curvature errors and traces. In particular the material comparison can be obtained without a disjoint normal-strip estimate. At the singular tips a change of angular coordinate and cancellation on the three compatible traces suffice. The estimates are local and apply unchanged on every lattice cover.

With the inputs stated below, the following constants work. Each upper bound is rounded up, each lower bound down. Here $Q_0,E_0,M_0$ denote the Jacobi form, gradient energy and mass at the welded center. A star denotes the corresponding quantities at the solution. Compare fields by material transport.

| Quantity | Bound |
| --- | ---: |
| Relative area error and relative gradient-energy error, each | ≤ 0.000000972030 |
| Coefficient of $E_0$ in $\lvert Q_*-Q_0\rvert$ | ≤ 0.000005564094 |
| Coefficient of $M_0$ in $\lvert Q_*-Q_0\rvert$ | ≤ 0.000648291404 |
| Flux error in units of $\sqrt{M_0}$ | ≤ 0.000003849040 |
| $\alpha$ in $Q_0\ge\alpha E_0-C M_0$ | ≥ 0.4309815 |
| $C$ in that inequality | ≤ 37.7823963 |

Each bound implies the corresponding looser entry consumed by [the doubled comparison](../../proofs/double.md). The proof also gives the displacement, graph cones, site radii, face area intervals, pressure sign and tip geometry used in [the acoustic](../../proofs/acoustic.md), [axial](../../proofs/axis.md) and [all-direction](../../proofs/directions.md) arguments. In particular the six axial hexagons have **zero bulk curvature and generally nonzero boundary coefficients**. That distinction matters in the signed comparison.

The calculation leaves separate obligations. It assumes an actual solution in the small weighted ball, the enclosed center quantities below and common incidence of the welded curves. It does not prove the right-inverse bound producing that ball, validate every implicit graph or enclose the 2,400 local metric tensors and 128 Robin records from scratch. The last two sets of enclosures are still required for the finite-element part of the all-frequency proof. Nothing here establishes optimality among unrelated partitions.

## Inputs and replay

Use [M. Jeong, paper 3, version 2](https://hexagonmath.org/2612.02396v2), specifically the [lifts, frames, weld and material norm in §2][s2], the [Jacobi convention and comparison in §3][s3] and the [chart specification in Appendix B][appb]. Source links refer to commit `6cf9bf96f940d0af0a2868072ed8fb23b8de515f`.

* Take the symmetric welded center specified there, with the same endpoints, reflections and common edge parametrizations. The two pentagons are graphs in the listed orthonormal frames, the mirror hexagons planar. Use the exact first three and sixth four-limb entries of the [surrogate][jets] for $a,b,s,\Delta p$. Projected pentagon edges are regular up to the ends with tangent making angle at most 0.05 radians with the oriented full chord. This is the quantity `dev` in the [curves output][curves], computed by the [oriented dot and determinant test][dev]. Reflection extends the half-edge checks on 12 and 8 to their full chords.
* The graph slopes are bounded by 0.11 and 0.175. Write $d=\min(0.14,\operatorname{dist}(y,\mathcal V))$ in the orthonormal projected plane, where $\mathcal V$ is the set of five vertices. Use the Frobenius bound $|D^2\widetilde h|\le 0.23d^{-0.36}$ up to open edges and the three center area intervals below. These are inputs from [the bulk record][bulk]. Its top-level `[REJECTED]` concerns two earlier bounds on *derivatives of mean curvature*, discussed in [Appendix A][appa]. The material estimate here uses the slope, height Hessian and area fields only. Reading the replacement status alone would be insufficient evidence.
* Assume a solution of the specified material equations with the full symmetries, common edge traces, correctly oriented pressure and 120-degree conditions, regular tetrahedral tangent stars and unit dodecahedral flux volume. Use the same mirror planes. Take the weighted norm of the displacement and pressure increment at most $r=4.502612\times10^{-8}$, the rounded [direct closure radius][master]. The regularity used is that of these charts, with the stated common traces and the ordinary differentiability on open faces and arms. The estimates below show why the tips are harmless for the second variation. This implication does not require nonlinear uniqueness.

From this directory run `python3 -B check.py`. Only Python 3.10 or later, its standard library and the [existing certificate](../../references/goal_b_coercivity_cert.json) are needed. To check the numerical extractions against the upstream files as well, use `python3 -B check.py --sources PATH`, where PATH is the root of the pinned Project Kelvin checkout. The four read-only upstream inputs are the surrogate, goal A master, curves and bulk JSON files linked above. The checker verifies their SHA-256 values against the pinned local certificate. No upstream program is imported. Roots are upper rational bounds certified by integer powers. Binary limbs are exact binary64 dyadics converted to rationals. All other decimals denote rationals.

## 1. Geometry from endpoints and tangent angles

### Chords and supports

Write $A=(0,b,a), B=(a,0,b), D=(0,1/2,1), U=(s,s,s)$. Put $m(x,y,z)=(x,-y,z)$, $o(x,y,z)=(1-z,1-y,1-x)$, $j(x,y,z)=(x,y,2-z)$. Use the cycles $A,U,B,mU,mA$, $D,A,U,oU,oA$, $mA,A,D,jA,jmA,mD$. To avoid square roots in position arithmetic, use unnormalized projected coordinates. The corresponding weights convert squared coordinate distances into squared physical distances.

| Face | Projected coordinates | Weights | Disk center |
| --- | --- | --- | --- |
| F1 | $((z-2x)/5,y)$ | $5,1$ | $(-.018,0)$ |
| F2 | $((z-x)/2,(1.5-x-y-z)/3)$ | $2,3$ | $(.212,0)$ |
| F3 | $(y,z-1)$ | $1,1$ | $(0,0)$ |

The estimates in this section are in physical lengths in these planes. Use $\gamma=.05$ on the pentagons. For F3 the inverse of orthogonal projection from the mirror plane has condition number $\sqrt5$ or $\sqrt6$, since the absolute dot of the two plane normals is $1/\sqrt5$ or $1/\sqrt6$. Under a planar invertible linear map $L$ the absolute angular derivative on unit directions $t$ is $|\det L|/|Lt|^2$, bounded by the condition number. Thus $\gamma=2.45(.05)$ works there.

For a chord of length $l$, use coordinates along and across it. Every arc point has along-coordinate $x$ between 0 and $l$, measured from the initial vertex. Integrating the tangent cone from both ends bounds its transverse displacement by $\tan\gamma\min(x,l-x)$. The arc lies inside the two triangles with heights $l\tan\gamma/2$. The chord length divided by $\cos\gamma$ bounds arclength. To bound radius from a proposed disk center $c$, test the vertices and the chord midpoint plus that height.

Let $h$ be the positive signed distance from $c$ to the chord line, with $c$ to the left. Let $x_0$ be the along-coordinate of $c$. The outward support at each point, the scalar product of its displacement from $c$ with the outward unit normal, is at least

$$
 h\cos\gamma-\tan\gamma\max(|x_0|,|l-x_0|).
$$

Indeed $|x-x_0|+\min(x,l-x)\le\max(|x_0|,|l-x_0|)$. In the arithmetic use $\cos\gamma\ge1-\gamma^2/2$ and $\tan\gamma\le\gamma/(1-\gamma^2/2)$.

The program checks convexity of the chord polygons, pairwise projected vertex distances above .31, and distances from every vertex to every nonincident arc above .21 by the line distance minus triangle height. The chord angles are obtuse with cosine greater than −.9. In particular they are below 2.7 radians. The resulting support and radius estimates are

| Face | Support lower bound | Radius upper bound | Perimeter upper bound |
| --- | ---: | ---: | ---: |
| F1 | .31134 | .43860 | 2.521 |
| F2 | .24055 | .40730 | 2.117 |
| F3 | .32124 | .50001 | 2.855 |

For all three faces use support $h_0=.23$ and radius $P_0=.55$, improving the radius to $P=.45$ on each pentagon. Every chord homotopy avoids the closed disk of radius $h_0$ about the given center. This follows from the same support calculation since the transverse triangle height is at most $\tan\gamma\max(|x_0|,|l-x_0|)$. Winding is therefore one around any point inside this disk. The support sign makes the argument about that point strictly increasing. The boundary is simple and the disk is in its star kernel, meaning every segment from a point of the disk to a point on the face stays in the projected face.

### Distances to chamber sites

The two sites on each pentagon project to a common foot, respectively $(0,0)$ and $(.25,0)$ in the table. On F1 the physical height is $(x+2z)/\sqrt5$ and the two site heights are $0,\sqrt5/2$. On F2 these quantities are $(-x+2y-z)/\sqrt6$ and $\pm\sqrt{3/8}$. The center areas used below, with the last row expressed as a **quarter**, are

| Face | Lower | Upper |
| --- | ---: | ---: |
| F1 | .43801317402927 | .43801317403525 |
| F2 | .30522875295197 | .30522875296525 |
| F3 quarter | .1381479051899790 | .1381479051899791 |

Every pentagon projection point is within .38 of the boundary by the projected area. A closest segment stays in the domain. Every boundary point is within .30 in projected arclength of an endpoint. Thus extending extrema of normal distances at the vertices costs at most $.68$ times the slope. Denote the resulting upper bound by $H_f$ for either site, and the planar distance bound by $P_f$, obtained from the disk radius plus the disk-center to foot distance. With site separation $l_f$ the support on either spatial side is at least

$$
 (l_f-H_f-P_f\,\text{slope})/1.02 .
$$

For F3 use height .5 and zero slope. After the transport in Section 2 the supports are above .35, and the distances to incident sites are below .806, .884 and .708 respectively. Every point of a coned chamber inherits the same upper radius bound as the boundary.

## 2. A material estimate using the star disk

Put $R=.14$ and $W=D^2V$ for the spatial displacement $V$ in a pentagon chart. From the [weighted norm][s2], with Frobenius norms including all mixed multiplicities, put

$$
 X^2=\int |W|^2/d,\qquad Y^2=\int d\,|DW|^2,\qquad
 X^2+Y^2+L^2\le r^2.
$$

Here $L^2$ contains the two lower derivative terms with weights $d^{-5},d^{-3}$ after affine subtraction on the disjoint radius-$R$ caps, together with the squared tip values and first jets. Keep this distinction, since first derivatives may have nonzero affine jets. The full norm charges both complete pentagons.

**A trace bound.** One has $\int|W|^2\le R X^2$ and $\int|\nabla |W|^2|\le2XY$. Apply divergence to $(y-c)|W|^2$, using the support just proved. The top eigenvalue of the two-by-two quadratic form gives

$$
 \int_{\partial\Omega}|W|^2\le \frac{2RX^2+2PXY}{h_0}
 \le T_2(X^2+Y^2),\qquad
 T_2=\frac{R+\sqrt{R^2+P^2}}{h_0}<2.66.
$$

The weak product rule is valid since $W,DW$ are locally square-integrable and the product is integrable on the whole domain. On open arms the trace agrees with the squared trace of $W$.

For a compactly supported scalar of bounded variation in the plane, $\|f\|_2\le |Df|/(2\sqrt2)$. For smooth functions, bound $|f|$ by half the total variation on each of the two coordinate lines, multiply and integrate. The product of the two directional variations is at most $|Df|^2/2$ by the Euclidean triangle inequality. Mollification proves the statement for bounded variation. Zero extension adds exactly the boundary jump. Applying this to $|W|^2$ gives

$$
 \|W\|_4\le C_4\sqrt{X^2+Y^2},\qquad
 C_4^2=.354(1+T_2),\quad C_t=\sqrt{T_2}.
$$

The same calculation gives $\|\sqrt d\,|D^2V||D^2U|\|_2\le\sqrt R\, C_4^2\|V\|_{\rm mat}\|U\|_{\rm mat}$, below .49 for two unit increments. The notation $\|\cdot\|_{\rm mat}$ refers to this weighted material norm.

**Uniform bounds.** Write $B$ for the star disk, $A=|B|$, and $D^2=P^2+h_0^2/2$. The affine jet terms and remainders give

$$
 \|DV\|_2\le\sqrt{R^3+\pi R^2}\,L,\qquad
 \|V\|_2\le\sqrt{R^5+\pi R^2(1+R^2)}\,L .
$$

This follows by the triangle inequality and then Cauchy–Schwarz across independent parts of $L$. For instance the first jet on a cap of area at most $\pi R^2$ contributes at most the square root of that area times the jet norm. The caps are disjoint. These bounds and $W\in L^4$ imply $V\in W^{2,4}$ on the Lipschitz domain by ordinary planar Sobolev embedding.

From any $y$ average the segment formula for $DV$ over $z\in B$. The mean square of $|z-y|$ is at most $D^2$. At fraction $t$ along the segment, the mean fourth power of $|W((1-t)y+tz)|$ is at most $\|W\|_4^4/(t^2 A)$. Hölder and $\int_0^1t^{-1/2}dt=2$ therefore give

$$
 \|DV\|_\infty\le A^{-1/2}\|DV\|_2+2D A^{-1/4}\|W\|_4
 \le G r,\qquad
 G^2=\frac{R^3+\pi R^2}{A}+\frac{4D^2 C_4^2}{\sqrt A}.
$$

One may first apply this to smooth approximations and pass by $W^{2,4}$ convergence. The same segment argument for $V$ uses $\|DV\|_\infty$. Thus

$$
 \|V\|_\infty\le K r,\qquad
 K= \sqrt{\frac{R^5+\pi R^2(1+R^2)}{A}}+DG.
$$

The checker gives $G\le1.8157332$ and $K\le1.4839798$.

**Metric and flux.** Put $e=Gr$. For a unit-speed planar hexagon boundary $Y(s)$ relative to its center and the common boundary displacement $U(s)$, use the extension $\rho Y(s)\mapsto\rho(Y(s)+U(s))$. The curved graph projection shortens arclength, so $|U'|\le e$. The derivative of the displacement is $[U,U'][Y,Y']^{-1}$. Its norm is bounded by

$$
 F=(K+P_0G)r/h_0.
$$

For points $x,y$ of any star domain, the two disks $(1-t)x+tB,(1-t)y+tB$ meet when $2th_0=(1-t)|x-y|$. The paths through their contact point have total length at most $(P_0+h_0)|x-y|/h_0$, by the star property. Thus the displacement on each projected domain has Lipschitz constant below one. This gives an injective planar perturbation and hence a true graph for each pentagon. On the hexagon this map fills the region delimited by the transported curves. Only its first derivatives are used. On pentagons the slope changes to at most $(\text{slope}+e)/(1-e)$, below .111 and .176 respectively. A unit normal along the straight material homotopy has derivative at most $e/(1-e)<2\times10^{-7}$.

All relative length factors lie between $1-F$ and $1+F$, since $F>e$. The product and ratio of two singular values give area and gradient bounds

$$
 j=2F+F^2,\qquad g_d=2F/(1-F).
$$

For chamber fluxes Cauchy–Schwarz gives $j\sqrt{2\cdot14\cdot.56}\sqrt{M_0}$ in Euclidean norm, since each wall enters two chamber sums, any face has area below .56 and each chamber has at most fourteen faces. This also works for identical unit-modulus phase factors multiplying both integrands. In a Bloch comparison the pulled-back field retains its physical phase. Replacing that phase by one evaluated at a different spatial point would need a separate estimate. The face area intervals in [directions.md](../../proofs/directions.md) follow by multiplying the center bounds by $1\pm j$. The pressure entry can change by at most $r$, keeping it in $(.16,.17)$. The sign in the graph equation is $-g^{ij}N\cdot X_{ij}=\Delta p$ on F1 with $N$ pointing from the twelve-faced chamber to its neighbor. Hence the graph height cannot have an interior minimum below its boundary values. Both extrema are boundary-controlled on F2 by the zero right side.

## 3. A check on the actual lifted incidence and degree

The checker applies all signed coordinate permutations, adding $(1,1,1)$ for an odd underlying permutation, to the three cycles and both incident sites. For F3 it uses the site $(-1/2,0,1)$ across the mirror. In the first two frames the cross product of the planar basis vectors is the **negative** of the given normal. Reverse those two cycles. Reverse again under a negative determinant or swapping the two site roles. Only common period shifts are used to normalize a wall.

In each lifted chamber the resulting cycles are connected by their edges, with opposite orders on the two copies of every edge, degree three at each vertex and counts $(20,30,12)$ or $(24,36,14)$. Thus the boundaries are spheres. At each of the 92 edges there is one wall per pair of three lifted sites. The 46 vertex links each contain all six pairs of four incident edge germs and all six pairs of four chamber lifts. The chamber link triangles fill the tetrahedral sphere. Together these checks give a closed oriented three-manifold by pairing the coned chambers. Its pieces are 24 walls each of types F1 and F2, six of type F3 and eight chambers.

As in [the realization argument][s2], map each cone with apex $z$ by $z+t(X-z)$ to the torus. This is well defined by common traces. Positive support makes every open piece orientation preserving and locally injective for $t>0$. The degree, integrating the determinant and pairing the two sides, is

$$
 0<\deg\le
 \frac{24\sqrt{5/4}(.438015)+24\sqrt{3/2}(.305230)+6(.552594)}{24}
 <1.003.
$$

The denominator is three times the torus volume. Indeed each paired integrand before division by three is the site jump dotted with the normal. Lower-dimensional seams have measure zero. Regular values off their images count preimages positively, so the degree is one.

For completeness the fibers on the seams are finite. Radial projection on a curved face has injective differential up to its boundary by the support bound. Local injectivity on the closed domain follows by comparing to the derivative at the point, integrating its uniformly small difference along the short paths of Section 2. On the flat plane use ordinary central projection. On each compact lifted face finitely many such neighborhoods suffice and only finitely many deck translates can occur. Cone apices contribute at most one point per cone. Around each isolated preimage, choose a neighborhood with boundary missing the target. Its local degree is positive by taking an arbitrarily close interior image value avoiding the seams and then using constancy of degree. Therefore no fiber has two points. The map is a homeomorphism. This supplies embeddedness conditional on the specified material solution. Unit volumes for the two twelve-faced chambers now follow from the flux assumption. The other six have equal volumes by symmetry and jointly fill volume six.

## 4. Boundary sign and the error in the Jacobi form

### A sign check by differentiating stationarity

Use $A=-D_f n$ for the shape operator. At a junction take cyclic oriented normals $n_i$, outward conormals $\eta_i=\sigma(n_{i+1}-n_{i-1})/\sqrt3$ and tangent $\tau$. Write $\kappa_i=A_i(\eta_i,\eta_i)$. For a moving ambient field decompose its velocity as $\phi_i n_i+\beta_i\eta_i+\lambda\tau$, where $\sum_i\phi_i=0$. Work with perimeter minus the pressure-weighted volumes. The interior first-variation coefficient is $\operatorname{div}_f n-p_{bc}$. Its material derivative at constant mean curvature is $-\Delta_f\phi-|A|^2\phi$, since the tangential derivative of the constant vanishes. Integration by parts produces the boundary term $-\phi\partial_\eta\phi$.

The first variation also includes the velocity paired with the sum of outward conormals. Differentiate this sum. Its tangent component vanishes by differentiating orthogonality to the common tangent and using balance. Its normal component on face $i$ is $\partial_{\eta_i}\phi_i+\kappa_i\beta_i+\lambda A_i(\eta_i,\tau)$, obtained by differentiating orthogonality to $n_i$. The first term cancels the integration by parts term. The last terms sum to zero against $\phi_i$, since the transverse frames rotate at a common rate. Using $\beta_i=\sigma(\phi_{i+1}-\phi_{i-1})/\sqrt3$, the remaining term equals

$$
 \sum_i\kappa_i\phi_i\beta_i=\sum_i q_i\phi_i^2,\qquad
 q_i=\frac{\sigma}{\sqrt3}(\kappa_{i+1}-\kappa_{i-1}).
$$

This fixes the **plus** sign without assigning a sign by the predominant value on a curve. At a mirror the two cyclic curvatures are opposite and the flat one vanishes. The two curved $q$ values are equal and the flat one is their negative double. Rotation gives zero $q$ on seam 8. The equality $\sum_i q_i=0$ persists at the welded center by this definition even before stationarity.

The identities can be localized away from tips. The bulk $L^4$ and boundary $L^2$ estimates below, together with the corresponding $W$ estimates, justify passage to the weak formulas on open strata by smooth approximation. On a shell of radius $s$ the area is $O(s^2)$. The potentially omitted boundary flux from integrating by parts against an $H^1$ field is bounded after averaging by $s^{-1}\int_{\rm shell}|Fv|$, with $F\in L^4,\ v\in L^6$. This tends to zero by Hölder with factor $O(s^{1/6})$. For smooth ambient velocities the derivative of the material curvature expression uses at most a bounded multiple of $1+|A|$. The same excision therefore suffices at moving tips.

For translation speeds $u_i=n_i\cdot a$, the interior Jacobi operator vanishes by constant mean curvature. The edge flux $\partial_{\eta_i}u_i+q_i u_i$ is common to all three faces. Indeed the part $-\kappa_i\beta_i+q_i u_i$ is independent of $i$ using $\sum u_i=\sum\kappa_i=0$. The latter follows from the pressure cycle and $\sum n_i=0$ applied to the common edge curvature vector. This proves annihilation against arbitrary compatible tests. Chamber flux vanishes by the divergence theorem. Flat normals in all three directions establish independence.

There is no unresolved sign choice when transferring the edge term from the solution to the comparison surface. Along the material homotopy a unit tangent to the common edge varies by at most $qe$, where $q=1/(1-e)$ and $e$ is the curved derivative bound in Section 2. Differentiate the normalized transported tangent to see this. The same bound holds for the face normal, so the outward conormal varies by at most $2qe$ using its cross product with the tangent. The change in $\eta_i\cdot(n_{i+1}-n_{i-1})$ is at most $6qe$. It starts at $\sigma\sqrt3$ on the solution and has magnitude greater than 1.7 throughout. This checks the sign convention used in [the regular-arc evaluation][regular]. It does not supply the interval bounds on the magnitudes of the individual curvatures.

### Quantitative comparison

Use $z=1.02$ for the graph area and length factor. For polar radius $s$ about a vertex, the angle between an arm and its radial direction is at most $2\gamma$, since the latter is an average of tangents. On a pentagon the arclength derivative is at most $1.01$. A radius-.14 cap meets only the two incident arms. Its opening is less than $\pi$, by the checked chord angle upper bound and $2\gamma$. Integrating the Hessian bound gives upper bounds $B,T$ for its planar $L^4$ and boundary $L^2$ norms on one pentagon,

$$
 B=.23\left(.45R^{-1.44}+5\pi R^{.56}/.56\right)^{1/4},
 \qquad T=.23\left(3R^{-.72}+10(1.01)R^{.28}/.28\right)^{1/2}.
$$

The clipped part is overcounted. These bounds are on the **center**, with the corrected curvature controlled in norm.

Put $q=(1-e)^{-1}$. In the material homotopy the chart differential has smaller singular value at least $1-e$. Its metric $g$ satisfies $\|g^{-1/2}\dot g g^{-1/2}\|\le2qe$. For an orthonormal material frame $B_t$ solve $\dot B_t=-g^{-1}\dot g B_t/2$, so $\|\dot B_t\|\le q^2 e$. For the unit material conormal $b$, normalize $g^{-1}$ applied to a fixed planar covector, giving $\dot b=-(I-bb^Tg/2)g^{-1}\dot g b$ and $|\dot b|\le2q^2 e$. The normal speed in the homotopy is bounded by $qe$. Differentiate the frame against the center Hessian and then add $W$ in the final frame. The differences in second forms and conormal curvatures in the same two norms are at most

$$
 a=q^2 C_4r+3q^3eB,\qquad c=q^2 C_t r+5q^3eT .
$$

Here $C_t r$ is the trace bound in Section 2. The symbols $a,c$ in this display are local constants.

Thus planar $L^2$ bounds on the differences of the squared bulk curvature density and signed edge density are

$$
 L_b=z[(1+e)^2 a(2B+a)+(2e+e^2)B^2],
 \qquad L_e=z\sqrt8[(1+e)c+eT].
$$

For the latter let $S_i=ds_0/d\ell_i\in[1,z]$ convert receiving projected arclength to welded arclength. In an integral involving a contributing face $j$, $S_i^2 d\ell_i=S_i S_j d\ell_j$. The edge speed ratio differs from one by at most $e$, since each edge has a curved sender. The cyclic coefficient costs $2/\sqrt3$, and summing squares on at most six receiving edges costs $\sqrt6$. The same formulas cover the flat receiver with zero bulk term.

For a test on a planar domain let $P_t=\int(|\nabla v|^2+t^2|v|^2)$, $t=12$, $A_0=2/h_0,\ B_0=P_0/h_0$. Divergence of the position times $|v|^p$ gives the boundary bound $A_0\int |v|^p+pB_0\int |v|^{p-1}|\nabla v|$. Apply the zero-extension inequality above successively to $|v|^2,|v|^3$, then this boundary inequality for $p=4$. The bounds for $\|v\|_4^2,\|v\|_6^3,\|v\|_{4,\partial}^2$ have factors $P_t,P_t^{3/2},P_t$ respectively and constants

$$
 b_4=.354(A_0/t^2+(1+B_0)/t),\quad
 b_6=.354b_4(A_0/t+3(1+B_0)),\quad
 b_t=\sqrt{A_0b_4^2+4B_0b_6}.
$$

Use $P_t\le z E_0+t^2 M_0$. Hölder gives the two coefficients $g_d+z(L_b b_4+L_e b_t)$ and $t^2(L_b b_4+L_e b_t)$ reported at the start. These estimates sum over receiving faces with no dependence on the number of cells.

## 5. Singular tips and a lower bound for the welded form

### Radial geometry

At any junction let $l$ be the nearer endpoint distance in welded spatial arclength. On each curved contributor the clipped projected distance to a tip is at least $.97\min(.14,l)$ by the chord cones and $\cos(.10)/z>.97$. Other tips have clearance above .21. Thus the individual coefficients have magnitude at most $.27\min(.14,l)^{-.36}$. The exact cancellation on cyclic zero-sum traces in [double.md, equation (2)](../../proofs/double.md) lets us use $.157\min(.14,l)^{-.36}$ times the **sum** of the three squared traces. This step is done before estimating the three integrals separately.

On any receiver, arclength per unit projected radius from the endpoint is below 1.032, by $z/\cos(.10)$ on pentagons and $1/\cos(.245)$ on hexagons. Hence the incident end is nearer in the radius-.14 cap. Inside such a cap replace $l$ by its lower bound $s$, the projected radius. Outside radius-$a$ caps use $l\ge a$.

Write the projected angular interval at radius $s$ as $[\psi_-(s),\psi_+(s)]$ with width $\omega(s)$. On pentagons its width ratio is at most $(\pi/2+.10)/(\pi/2-.10)$. Along a fixed fraction of the interval, $|s\psi'|\le\tan(.10)$, by taking the convex combination of the arm derivatives. A one-dimensional radial estimate for a scalar pulled back at that fraction therefore costs at most

$$
 \frac{\pi/2+.10}{\pi/2-.10}\sec^2(.10)<1.25
$$

in energy, and the width ratio alone in mass. This is sufficient for the **bulk-only** cap bound in the local comparison. It avoids estimating variation of opening from the planar curvature of the arms. Distinct disks are disjoint by the pairwise vertex distance check.

The program checks every reported lower and upper tip-distance list for basic consistency, tests the $.085$ active-radius rule and recovers the eight corner cells. The full-cell upper radii there are below .00651. Including the parameter reversals of Appendix B gives 12 singular segments and 128 regular records, with seam 8 treated separately. Mirror coefficient intervals agree with the factor −2, the three free-edge intervals allow a zero sum, and the three speed records agree exactly. Reversing one mirror coefficient in a copy fails a test even though all the bulk data stay identical. These consistency tests do not certify enclosure of the actual functions.

### What the interval consistency tests distinguish

For a parameter triangle write $A=\ell LL^T$ for the stored lower tensor and $G=Jg^{-1}$ for the true area-weighted inverse metric. Since $\det G=1$, a lower tensor also implies an upper tensor,

$$
 A\le G\le A/\det A .
$$

Indeed the two eigenvalues of $A^{-1/2}GA^{-1/2}$ are at least one and have product $1/\det A$. At any shared knot, each incident lower tensor must fit below every other incident upper tensor. The checker tests both diagonal entries and the determinant of the difference by exact fractions, with all 2,400 triangles represented. One ordering per pair suffices. For positive two-by-two matrices $A,B$, the condition $B\le A/\det A$ gives $A^{-1}\le B^{-1}/\det A$. Conjugating by a quarter turn gives $A\le B/\det B$. This uses the linearity of adjugation in dimension two. There are 1,323 patch knots and 16,953 pairs at these knots, counting a pair again at another common vertex.

Since $g=J\operatorname{adj}G$, the same test bounds the squared physical speed on parameter axis $e$ between $J_-e^T\operatorname{adj}(A)e$ and $J_+e^T\operatorname{adj}(A)e/\det A$. Intersect all applicable intervals at the same knot, including regular edge speeds, with parameter reversals for the two upper sides of the pentagon charts. Use adjacent regular Robin intervals simultaneously, then test the mirror or cyclic identity at each available knot. Continuity is used only within a single chart for the metric, and on the common open edge for the curvatures. Reversing the flat 24 parameter alone fails the common speed test at knot zero. Changing the sign of the flat 24 coefficient alone fails the mirror relation. A simultaneous global sign change would pass the cyclic test. The translation identity in Section 4 supplies a separate sign test.

With `--sources`, the checker reads the 5,384 panel intervals in the independent goal A arclength table. It verifies increasing exact dyadic parameter endpoints and intersects the prefix and suffix differences with the integral of the published speed ranges. On the 984 overlaps with regular goal B segments the ranges of the two speed records are intersected before integration. On the straight axis use the exact squared speed $3(1/2-s)^2$ from the locked endpoint. Nonaxial terminal panels carry only the two arclength differences. Starting at the midpoint for 12 and 8, and at zero for 24 and 48, propagate intervals for possible prefix lengths through the mesh, intersecting again with both tabulated cumulative lengths and the full length. Nonempty intervals are necessary for the reported enclosures to describe the same curves. This is an arithmetic consistency check. It does not replay the implicit-function construction of the 5,384 panels.

### A separate global estimate on compatible fields

For this estimate only take $a=.004,b=.12$. First apply the radial inequality

$$
 |v(s)|^2\le2|v(u)|^2+2\log(u/s)\int_0^b |v'|^2r\,dr
 \qquad (0<s<a<u<b).
$$

Average in $u$ with density $2u/(b^2-a^2)$ and integrate against $s^{p-1}$. Put $I_p=a^p/p,\ L_p=I_p(3.402+1/p)$, using $\log(b/a)<3.402$. The annular mass and disk energy factors are at most $4I_p/(b^2-a^2)$ and $2L_p$. The bulk potential in the cap has density bounded by $.23^2 z s^{.28}$ in polar coordinates. Use the bulk distortion 1.25 above, giving planar energy and mass costs

$$
 g_a=1.25(2)(.23)^2 z L_{1.28},\qquad
 m_a=1.25(4)(.23)^2 z I_{1.28}/(b^2-a^2).
$$

For each arm use an inward angular strip of width $w=.64$. These strips are disjoint since every opening exceeds $\pi/2-.245>1.28$. At fixed radius integrate the derivative of $(1-\theta/w)|v|^2$ in the strip variable from the arm. For $W=.157s^{-.36}$ and $\eta=.12$, Young's inequality gives

$$
 W|v(s,0)|^2\le(W/w+sW^2/\eta)\int_0^w|v|^2d\theta
             +(\eta/s)\int_0^w |v_\theta|^2d\theta .
$$

Set $F(J)=.157J_{.64}/w+.157^2 J_{1.28}/\eta$. Apply the radial estimate to the first term. In the translated strip coordinates the radial and angular energy coefficients combine by taking their maximum. The angular shear has absolute value at most $\tan(.245)<.254$ and unit area factor. Thus the edge costs are bounded by

$$
 g_e=1.032(1+.254)^2\max(2F(L),\eta),\qquad
 m_e=1.032(4)F(I)/(b^2-a^2).
$$

These arguments first apply to smooth functions on a single face and extend by density and Fatou. Only the separate pointwise cancellation step uses compatibility, so a simultaneous smooth approximation respecting junction constraints is unnecessary.

Outside the small caps take $Q=.157a^{-.36}$. By divergence on the entire receiving face,

$$
 \int_{\partial f}|v|^2ds_0\le
 (2z/h_0)M_0+2z^{3/2}(P_0/h_0)\sqrt{E_0M_0}.
$$

Using the complete boundary for this nonnegative overestimate is allowed. Since planar energy is bounded by $zE_0$, Young's inequality with $\delta=.37$ gives $|Q_0(v)-E_0(v)|\le(1-\alpha)E_0(v)+CM_0(v)$, where

$$
 \alpha=1-z(g_e+g_a)-\delta,\qquad
 C=m_e+m_a+.23^2a^{-.72}+2zQ/h_0+
       (z^{3/2}P_0Q/h_0)^2/\delta .
$$

The exact checks imply the stated bounds. These estimates use real and imaginary parts additively. On a Bloch fiber they apply to the physical quasiperiodic fields with their physical gradients. No assumption of periodicity of an individual chamber lift enters the estimates.

[s2]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/02_goal_a_existence.tex
[s3]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/03_goal_b_coercivity.tex
[appa]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/appendix_a_goal_a_details.tex
[appb]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/appendix_b_goal_b_details.tex
[jets]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json
[curves]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_curves_cert.json
[dev]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_curves_and_traces.py#L1181-L1241
[bulk]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_bulk_cert.json
[master]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/goal_a_master_cert.json
[regular]: https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/goal_b/verify_goal_b_coercivity.py#L160-L202
