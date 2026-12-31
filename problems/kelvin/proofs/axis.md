# Smooth stability along an entire coordinate axis

## Statement and scope

Use the conditional hypotheses on the true Weaire–Phelan equilibrium in double.md and acoustic.md, including the material estimates, the geometric assumptions specified in Section 2 below and the endpoint metric and Robin enclosures. Write e₁,e₂,e₃ for the Cartesian basis. Put R=π/2. Along k=r e₁, 0<r≤R, we obtain the conditional bound

    Q_k(v) ≥ (r²/40000) M(v)                                           (1)

on every compatible volume-preserving H¹ field in this Bloch fiber. Symmetry gives both signs and all coordinate axes. In particular the smooth second variation is positive modulo translations on **every** rectangular cover with an arbitrary number of primitive cubes along one axis and one cube in each other direction. A period group with several enlarged directions can admit oblique waves outside the theorem. No result on finite changes of topology follows.

All integrals count a wall once unless a chamber boundary is specified. The periodic field v denotes physical speed exp(i r x₁)v. Define Q_r=Q₀+r L+r² B on it, with L as in acoustic.md, B(v)=∫|P_f e₁|² |v|² and P_f the tangential projection. M and E are squared L² norm and integrated squared gradient, respectively, without the phase. Paired forms are conjugate linear in the first entry. Write n for the oriented unit normal, T_j=n·e_j, s=M(T_j)∈[7,7.1].

For a marked lift of chamber i let x denote the first coordinate relative to its site. The i-th component of C_r is the integral of exp(i r x) times the outward speed of the periodic field over that lift. Moving the origin of this phase separately in each chamber preserves the norm. Write Γ for r=0 and X for r=R. The endpoint inequalities apply even to fields with **nonzero** endpoint fluxes, for which we will pay explicitly.

## 1. The endpoint estimates

The coordinate reflections about zero act on normal speeds by transporting each outward scalar, with the sign from any reversal of the chosen oriented face. In a physical endpoint space let a triple of bits denote the three odd parities. The two reflections transverse to e₁ act at every r, so we can prove (1) on their four joint subspaces. Reflection in x₁ acts separately at the endpoints on the respective physical fields. In the periodic representation we also use the ordinary untwisted first reflection. It need not commute with Q_r.

The following lower estimates have the form

    Q_r(v)+p ||C_r v||² ≥ μ M(v)+η E(v).

The only positive η is at Γ. There the energy is untwisted. In single-odd Γ sectors impose mass orthogonality to the corresponding translation. The sectors 010 and 001 are interchangeable in the bounds. The sign in the first column identifies the physical endpoint.

| Endpoint and bits | μ | η | p | reserve | finite mass shift | finite penalty | d |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Γ 110,101,011 | 1.196 | .519 | 0 | .52 | 1.2 | .5 | 0 |
| Γ 010,001,100 | 2.24 | 0 | .57 | .00002 | 2.295 | .5 | .043 |
| X 010,001,110,101 | .46 | 0 | .40 | .00002 | .491 | .35 | .029 |
| Γ 110,101,011,111 | 3.40 | 0 | 0 | .00002 | 3.45 | .5 | 0 |
| X 011,111 | 3.40 | 0 | 0 | .00002 | 3.45 | .5 | 0 |
| Γ 000,100 | 2.70 | 0 | .85 | .00002 | 2.80 | .75 | .075 |
| X 000,100 | 1.65 | 0 | 1.12 | .00002 | 1.788 | 1 | .120 |

Here and below all decimals used in inequalities are exact rationals. The computations axis.py and longitudinal.py use the integer lower matrices in double.md with the table's gradient reserve and finite price P. The interpolation constant K is bounded by .001. For rows with p>0, the flux estimate of acoustic.md and weighted Cauchy–Schwarz give

    P ||C_h v_h||² ≤ p ||C_r v||² + d M₀ + .4 ℛ,
    1/p + [(1+j) .095 + (10/3) j]²/d + 11 K/.4 ≤ 1/P .

Here M₀ and ℛ are comparison mass and remaining interpolation energy in double.md. For p=0 every tested sector has zero discrete pressure dimension and costs nothing. For mass shift λ the resulting lower mass coefficient is at least

    [λ/(1+λ K/(1−f)) − d − e_m]/(1+j),

where f=.4 for p>0 and f=0 otherwise. The gradient coefficient is at least (reserve−e_g)/(1+g_d). The tiny reserve in most rows absorbs the material gradient error directly. The auxiliary negative directions use up the whole negative index bound, except one more in each single-odd Γ block. There the true pressure-augmented form annihilates the corresponding translation. As in acoustic.md, the estimate passes to its mass orthogonal complement. This yields the table including repeated tests with different reserves.

## 2. Moment bounds used to compare fluxes

The following loose inequalities suffice. For each chamber let x be measured from its site in the first coordinate as above.

    ∫_∂i x² ≤ 1,     ∫_i x² ≤ .204 .                                (2)

For a barrel (a fourteen-faced chamber) with axis transverse to e₁, put w=2 on its two hexagons and w=1 elsewhere. We use

    |x|≤.77,     ∫_∂i w x² ≤ .92,     ∫_∂i w x⁴ ≤ .248 .              (3)

For each physical wall in the primitive block let Δ be the first-coordinate difference of the two neighboring lifted sites. Then

    D=Σ_walls area · Δ²,                  64/(s D) > .98 .             (4)

We give details of a conservative geometric derivation, so (2)–(4) can also be replaced by independent checks on the actual geometry. The external hypotheses for this step are as follows.

* Use the symmetric comparison faces, graph coordinates, exact vertex parameters and frames of [Jeong v2, Section 2](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/02_goal_a_existence.tex). Use the first three dyadic expansions in the [surrogate](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json). Assume slopes of the comparison pentagons at most .11 and .175 over the indicated orthogonal planes. Assume on their complete projected edges a tangent deviation at most .05 radians from the chord, as in the [tip geometry](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/03_goal_b_coercivity.tex#L355-L384). On the hexagon the corresponding inverse linear maps have condition numbers at most √6. Use the material comparison point displacement below 10⁻⁵ and relative area error at most 3·10⁻⁶. Take the F1, F2 and F3 full areas at both geometries below .4381, .3053 and .553 respectively.
* Use a true graph over each pentagon's plane, the flat hexagons and the pressure convention of that section. The F1 height is superharmonic in the graph equation (positive pressure jump), so has no interior minimum below the boundary minimum. The F2 height is minimal-surface harmonic and attains its extreme values on the boundary. The pressure entry used in wave_constants.py is positive even after its stated allowance. Equivalently for this argument one can assume the graph height bounds derived below. No pointwise curvature estimate on the corrected films is used.

Here is the arithmetic in axis_moments.py. Choose the site z=(.5,0,1) with barrel axis e₁. Write the three spatial coordinates as X,Y,Z. For F1 put u=(Z−2X)/5, v=Y, h=(X+2Z)/5. For F2 put u=(Z−X)/2, v=(1.5−X−Y−Z)/3, h=(−X+2Y−Z)/6. For F3 use (u,v)=(Y,Z−1). The projected metrics have diagonal entries (5,1), (2,3), (1,1). The graph heights in physical units are √5 h and √6 h. The pentagon Jacobian upper factors in these coordinates are 2.251 and 2.487. The face cycles and parameter dyadics are written literally in the script.

Each projected polygon is convex by rational cross products. The true object being covered here is the **comparison** projection. At every chord add its external triangle with apex above the midpoint, height at least .026 times the chord length, or .065 on the flat face. The tangent deviation bounds imply containment in the two-sided triangle strip with this height, by integrating from each endpoint. On the flat face the angle is at most 2.45 times the pentagon bound since the angular speed of an invertible linear map on directions is bounded by its condition number. The region is covered by the polygon and external triangles. Indeed the linear homotopy from each arc to its chord stays in the corresponding two-sided strip. The inward half is contained in the polygon by the neighbor half-planes, checked by the same cross products for the inward apex. Points left outside all these sets have zero winding. Upper integrals may count overlaps more than once.

For the pentagons each projected edge has length at most 1.002 times its chord. The height of any boundary point of the comparison graph differs from the mean of its endpoint heights by at most half the slope times that length, by integration from both ends. This gives h≥.230 on F1 and |h|≤.023 on F2 at boundary points. The comparison F1 height is always below .295. In physical units the maximum vertex height is below .573, every arc length is below .600 and the distance of any interior point to the boundary is less than .4 by the projected area bound. A straight segment to a nearest boundary point stays inside. Thus the height is at most .573+.11(.600/2+.4). The true boundary maximum principles transfer the lower F1 and two F2 estimates to the comparison interiors up to 2·10⁻⁵ in physical height, allowing one displacement in each direction. Clip the comparison heights to the stated intervals to perform all polynomial integrations. A final position allowance 4·10⁻⁵ per coordinate covers both clipping and transport to the true point. The center symmetry of the F2 comparison graph reverses v and h together, also after clipping.

For a transverse coordinate of a barrel, the sum of the two transverse moment integrals equals twice either one by site symmetry. In reference coordinates let H_l=Y^l+(Z−1)^l. The weighted moment of order l is thus bounded by summing integrals of H_l over F1,F2,F3 with coefficients 2,4,2. There are four, eight and two faces of the respective types, with the last counted twice. When F2 interchanges the neighboring barrels the isometry (X,Y,Z)↦(1−Z,1−Y,1−X) also interchanges their axes. These multiplicities therefore use a directed prototype. On F1 use |Z−1|≤1−u−.460. On F2 pair (u,v) with (u,−v) for v≥0. In each sum of two even powers about a common mean, increase the absolute offset. For Y use mean .5 and offset v+.046. For Z−1 use mean u−.5 and offset v+.023. This bounds the paired powers by convexity. The code clips triangles to v≥0 before doing this integral. All coordinate envelopes are below .769 before transport. For the power errors use derivative bound l on the unit interval and weighted comparison area below eight. The resulting bounds are .910882 and .247927, rounded upward.

For axial coordinates of a barrel, integrate the squares of .5+2u−h on F1 and u+v+h on F2. For the first use the center .295 and radius .065 for h. For the second use center zero and radius .023. Bound the absolute value of the affine term by interpolating absolute vertex values. Add the known two flat contributions with |x|=.5. For a twelve-faced cell its coordinate second moment equals four times the F1 integral of 5u²+v²+5h² by cubic symmetry. On each triangle with affine values a,b,c the mean of its l-th power is the sum of a^i b^j c^k over nonnegative i+j+k=l divided by (l+1)(l+2)/2, by elementary simplex integration. The upper bounds after transport are .680570 for an axial coordinate and .925544 for a twelve-faced cell. This proves the first part of (2). Integrate the divergence of x² times the site-relative position and use the radius 1.02 to get the second. Finally the total sum of squared site differences weighted by area is at most 24(1.25·.4381+1.5·.3053)+6·.553. By symmetry D is a third of that upper bound or smaller. This gives (4).

## 3. Two even transverse parities

Suppress the fixed transverse parity in the notation. This subspace contains T₁ and no other translation direction. Given a periodic field v with C_r v=0, let v₀ be its mass projection off T₁. We claim

    M(v₀) ≥ .98 (1−.204 r²/2)² M(v).                                (5)

Use the sum of the eight centered fluxes as a single functional W on the ambient space of all square-integrable wall speeds. Each wall has coefficient the difference of two unit exponentials with arguments differing by rΔ. Hence ||W||²≤r²D. The divergence theorem on each chamber gives

    |W(T₁)| = r |Σ_i ∫_i exp(i r x)| ≥ 8 r (1−.204 r²/2).

A unit vector in ker W has squared projection onto T₁/√s at most 1−|W(T₁)|²/(s||W||²). This proves (5). The sum of the volume constraints has removed the dangerous longitudinal component. Merely deleting a nearly dependent row would lose this information.

Set t=r/R. By (2) and the two incidences per film,

    ||C₀ v||² ≤ 2r² M(v),       ||C_R v||² ≤ 2(R−r)² M(v).

The endpoint inequalities on the physical fields apply to the sum over both first-coordinate parities. Use Q₀(v)=Q₀(v₀), C₀ v=C₀ v₀ and the exact identity

    Q_r(v)=(1−t)Q₀(v)+t Q_R(v)−R² t(1−t) B(v).

Since B≤M we obtain a coefficient of M at least

    (1−t) 2.70·.98 (1−.204 R²t²/2)² + 1.65 t
        − R² t(1−t) [1+2(.85 t+1.12(1−t))] > .10.                   (6)

On the subspace odd in both transverse coordinates the estimates cost no pressure and give the simpler bound 3.40−R²/4>2.7.

## 4. One odd transverse parity

Take the direction with the odd transverse parity to be e₂. The other choice is identical with the roles of the transverse coordinates exchanged. Decompose a periodic field as

    v=e+o+a T,       T=T₂,       e in 110,      o in 010,      o ⟂_M T.

The bits in this decomposition refer to untwisted reflections. The names e and o refer to parity under central inversion. Since C_r T=0 by the divergence theorem at every r, C_r(e+o)=0. The quadratic term B and the untwisted forms preserve inversion parity, while L couples opposite parities only. Set Z²=B(T). For r>0 minimize exactly in the complex translation amplitude a. The resulting function has the form

    F_r(e,o)=A_e+A_o + r J(e,o) + r²(B_e+B_o),
    A_e=Q₀(e)−|L(e,T)|²/Z²,         A_o=Q₀(o),
    B_e=B(e),                        B_o=B(o)−|B(o,T)|²/Z² .

Here J is a real bilinear cross term on the underlying real spaces. This follows by subtracting |L(e,T)+rB(o,T)|²/Z² from Q_r(e+o). The size of J is immaterial. We will match it exactly.

By the cancellation in acoustic.md and cubic symmetry,

    |L(e,T)| ≤ √[(s/2−D₁₂) E(e)] + √[.21 M(e)],
    D₁₂=∫ n₁² n₂² ≥ .655,       Z²=s−D₁₂ ≥ s/2.

The normal fourth moment is at least [10·.89(1−.89)+7·.83(1−.83)]/3 by the two normal cones. The off-diagonal shape entry has squared integral at most 1.26/6 by the six identical terms. Use .518 out of the available .519 gradient in the first row of the table to complete a square. With g=.518 Z²−(s/2−D₁₂)>0, this gives

    A_e ≥ .001 E(e) + [1.196−.21·.518/g] M(e)
        ≥ .001 E(e) + .945 M(e).

Put u=.31+.69t, v'=t/u. These are in [0,1] and u v'=t. Thus the coefficient of J at R using fields u e,v' o is exactly r. We have the identity

    F_r(e,o)=F_R(u e,v' o)+(1−u²)A_e+(1−v'²)A_o
              −R²[(u²−t²)B_e+(v'²−t²)B_o].                          (7)

Both B terms are bounded by the corresponding masses. The X estimate of the table applies to F_R. The minimizing translation there has zero flux and is mass orthogonal to both input fields. The physical X field can mix the two first-coordinate parities, for which we used the same constants. Therefore

    F_R(u e,v' o) ≥ .46[u² M(e)+v'² M(o)]−.40 ||C_R(u e+v' o)||² .


### Paying for the changed volumes

Odd transverse reflection forces all centered fluxes to vanish except for the two chambers whose barrel axis is e₂, where they are opposite. Those two chambers are interchanged by reflection, up to a period. Each has first coordinate of its site equal to one. For either chamber the first-coordinate reflection about its center preserves the lift. Thus its centered equation is

    ∫ [i sin(r x) e_out + cos(r x) o_out]=0 .

A test of one speed against a function f on this chamber contributes to the two-component flux norm at most √(∫ w |f|²) times the full surface mass norm of that speed. Indeed by reflection twice its chamber integral of |speed|²/w is at most M. Only the hexagons occur twice among these two boundaries modulo periods, and w=2 there.

Let X_e=√M(e), X_o=√M(o), H=.52 R/2, d=.92. Then (3) gives

    ||C₀ o|| ≤ R √d [ t X_e + H t² X_o ],
    ||C_R(u e+v' o)|| ≤ R √d [(u−t v') X_e + v' H (1−t²) X_o].       (8)

For the first use the centered equation, |sin z|≤|z| and 1−cos z≤z²/2. For the second subtract v' times that same equation from the endpoint flux. The cosine difference is at most (1−t²)z²/2 for z=R x, by integrating the sine. For positive z≤.77R,

    0 ≤ sin(tz)/t−sin z ≤ (1−t²) z³/6,

by integrating cos(tz)−cos z, using the continuous limit at t=0. In u sin z−v' sin(tz), the two terms (u−t v')sin(tz)/t and −u[sin(tz)/t−sin z] have opposite signs. Each has magnitude at most (u−t v') z because

    1−v'² = .31(1−t)(u+t)/u² ≥ .31(1−t²),      (.77R)²/6 < .31 .

Use oddness for negative z. This proves (8) with .248<d·.52².

### A finite certificate on the interval

The lower quadratic in X_e,X_o from (7) has diagonal coefficients

    (1−u²)·.945 + u²·.46 − R²(u²−t²),
    (1−v'²)·2.24 + v'²·.46 − R²(v'²−t²),

before subtracting .57(1−v'²) and .40 times the respective squared bounds (8). Here .945 and .46 denote multiplication by the displayed decimals. Increase R to 11/7 throughout these loss terms. Subtract .03 from both diagonal entries and multiply the matrix by u² to clear denominators. The first diagonal is a polynomial of degree at most four, the second at most six and the off-diagonal at most five. The first diagonal and the determinant are positive on [0,1]. The script axis_interval.py represents them exactly in the Bernstein basis by rational interpolation at degree plus one points. The degree bound is algebraic. Repeated bisection by de Casteljau gives only positive control numbers on two and three intervals respectively. The same calculation with degree five verifies (6) after replacing R by 11/7. The use of polynomial coefficients covers all frequencies between the interpolation points.

It follows that F_r ≥ .03[M(e)+M(o)]+.001(1−u²)E(e). To restore the translation, denote its minimizing amplitude by a*. Then

    Q_r ≥ F_r + Z² |r(a−a*)|²,
    √s |r a*| ≤ 1.45 √E(e)+.36 X_e+2.23 X_o .

The second line follows from the formula for the minimizing square, the bound on L, s/Z²≤2 and s≥7. For t≤.95, 1−u²≥.06. By weighted Cauchy–Schwarz and mass orthogonality,

    r² M(v) ≤ [R²/.03 + 1.45²/.00006 + (.36²+2.23²)/.03 + 2] Q_r
             ≤ 40000 Q_r .

For .95≤t≤1 use the X ball of bands.md, giving Q_r≥.04 M. This proves (1).

## What made the interpolation possible

Direct interpolation of a nonnegative spectral value at two phases can fail, since the quadratic in the phase bows below its chord. Here the cost of that curvature is bounded on the part of the field that stays after eliminating the exact transverse translation. Rescaling the two parities by different amounts while fixing their product transports the unknown cross term exactly. In the longitudinal case the centered sum of the constraints acts as an approximate projection of very high accuracy. Both ideas depend on the geometry rather than the number of primitive blocks.

