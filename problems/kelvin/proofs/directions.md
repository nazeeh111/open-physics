# From the translation kernel to every Bloch frequency

## Conditional all-frequency theorem

All results in this note are implications from the geometric assumptions specified below. Use the notation and admissible H¹ normal fields of continuum.md. In a primitive cube of side two write k=πq/2 for physical frequency, with q in [−1,1]³. Write v for the periodic factor of the speed and M(v) for the singly counted squared surface norm. Use the true, pressure-corrected Jacobi form Q_k. The centered volume derivative vector is C_k. For each k≠0 on ker C_k we obtain

    Q_k(v) ≥ (|k|²/200000) M(v).                                      (1)

At zero frequency the kernel on admissible fields consists precisely of the three translations. On a finite-index cover, sum (1) over all the nonzero characters and use the primitive bound at zero. This excludes a volume-preserving negative or extra zero direction on **any** such cover. The estimate is uniform after dividing out the long-wave factor. A positive gap in raw L² independent of the period is neither asserted nor generally possible. The same nonnegativity applies to compactly supported compatible tests in the lift with each chamber constrained. They embed without interacting copies on a sufficiently large finite cover. The general square-integrable version follows by the unitary Fourier transform on the block lattice, since all identifications involve finitely many translated blocks and the same trace estimates give bounded forms in the summed H¹ norm.

This is second variation in the fixed smooth network. It does not prove uniform nonlinear minimality, rule out a finite change of adjacency, compare to all nonperiodic partitions, or settle Kelvin's problem.

### Input boundary

Use the equilibrium, regularity, material and local enclosure hypotheses in double.md, the rounded inputs and translation identities in acoustic.md, and the additional geometric hypotheses in axis.md Section 2. Use the graph slope, tip and symmetry assumptions on the comparison charts and the stated material correspondence with the actual faces, including displacement below 10⁻⁵. On the actual surface use the angle bounds arctan(.111), arctan(.176) from the site normals. Require the area of one full face on the respective orbits at each geometry to lie in

    F1 [.438010,.438015]     F2 [.305220,.305230]     F3 [.552580,.552594].

These rounded intervals follow from the comparison area table in [Jeong v2 Section 2](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/02_goal_a_existence.tex#L480-L500) with the relative error .000003. The positive pressure jump is between .16 and .17 in the convention where mean curvature is a sum. The sixth four-limb coordinate used in wave_constants.py and the stated solution ball give these weaker bounds. We take these data as hypotheses. Our verification does not independently reconstruct the original analytic existence theorem, its interval charts, or the nonlinear argument in that preprint. The external paper's spectral conclusion is not a hypothesis.

### Strategy

The outer comparison (Z) of zone.md handles |q|≥.9. Its usefulness inside the sphere is that it prices a volume error for **every** field. We use it exactly at R=.9π/2. Write k=rθ, |θ|=1 and t=r/R in [0,1]. For the remaining region we compare the same two parity components at the endpoints 0 and R, with different weights whose product is t. After minimizing in the transverse translation directions, this matches the unknown mixed term of first order exactly. All changes in volume conditions are charged to a 16 by 16 matrix of integrals over individual walls. Wall moments through order four suffice for a rigorous upper bound on that matrix. The sign proof uses scalar controls on interpolation in both angle and radius.

## 1. Three geometric estimates

The facts about moments in this section are proved by rational inequalities in orbits.py and face_moments.py in conjunction with the arguments here and in axis.md. Let d_f be the vector between the sites incident to face f, oriented as its unit normal n from the first to the second site. Its length is denoted by l. Let N=d_f/l be the site direction. On F1, F2, F3 these lengths have squares 5/4, 3/2, 1. The numbers of walls are 24, 24 and 6. Put P=Σ area and s=P/3, so 7.05<s<7.052. For a constant vector a write T a = n·a. Symmetry gives M(Ta)=s|a|².

### 1.1 Normal fourth moments and the shear coupling

The divergence theorem in every chamber, with origin at the corresponding site, gives a small total tilt allowance

    Σ ∫ d_f·n = 24,        Σ l ∫ |n−N|² = 2(Σ l area_f −24) < .082.   (2)

On the axial faces the integrand of the second sum is zero. Define H(n)=Σ_j n_j⁴ and let h=H(N) on the given face. For δ=n−N one has N·δ=−|δ|²/2. The linear term in H is its tangential gradient dotted with δ minus 2h|δ|². The Taylor remainder is between 0 and 6|δ|² by the second derivative on the unit ball. The squared tangential gradient is 16(Σ_j N_j⁶−h²). The integral of the tangential term in absolute value is at most the square root of the second total in (2) times the square root of the total squared tangential gradient divided on each face by l and integrated.

For real orthonormal θ and b define

    D(θ,b) = ∫ (n·θ)²(n·b)²,     a = 2 Σ_j θ_j² b_j² ∈ [0,1] .

Signed coordinate symmetry of the fourth-order tensor gives

    D(θ,b)=(1−a)d + a(s−3d)/2,       d=(P−∫H(n))/6.

Indeed only fourth powers and paired squares survive. The second endpoint uses the two orthogonal face diagonals. The estimates above give d>.937 and (s−3d)/2>1.461. The upper bound D≤s/2 also follows by symmetrizing the gradient in acoustic.md, or by 4(n·θ)²(n·b)²≤(n·θ)²+(n·b)².

Use the shape operator S, extended by zero in the normal direction. By Gauss–Bonnet as justified in acoustic.md (C), ∫|S|²≤1.26. Its covariance on traceless symmetric matrices has trace at most H₀=1.26−10·.16²/3, because the component on the unit identity has squared integral ∫(tr S)²/3 and at least ten units of F1 area carry the nonzero pressure jump. The three off-diagonal directions have a common eigenvalue ≤H₀/3, and the traceless diagonal plane a common eigenvalue ≤H₀/2. The squared projections of sym(θ⊗b) on these spaces are (1−a)/2 and a/2. Thus

    ∫ |θᵀ S b|² ≤ J(a) = (1−a) H₀/6 + a H₀/4 .                     (3)

All these bounds hold for complex unit b with θ·b=0 by splitting into real and imaginary parts and using the corresponding weighted average of a.

### 1.2 Directional moments on every face

For the prototype of each orbit use the unnormalized (u,v,h) frames of axis.md. The reference point is the midpoint of the two sites plus the following displacement.

* On F1 use u=−.016 and v=0, with an additional .014 displacement along N away from the twelve-faced chamber. The physical height of the midpoint above that chamber's site is √5/4.
* On F2 shift the midpoint by −.016 times (−1,0,1), so the coordinate u changes from .25 to .234. The displacement is in the projected plane.
* On F3 use the midpoint itself.

Call this point y_f. In site coordinates the tangential displacement on F1 has components .064 d_j for |d_j|=.5 and −.016 d_j for |d_j|=1. For F2 use −.032 d_j on the axis of the first barrel and +.032 d_j on the second. These prescriptions transform under every signed permutation, including exchange of the endpoints where allowed. Thus they do not depend on an incidental orientation of a chart.

On the true face let X be any unit directional component of the tangential projection of position relative to y_f **in the reference plane**, and let Y be the component along N. In this subsection the expectation is uniform surface area on that one face. The following table gives absolute bounds. The third column is a lower bound. Columns two, four through seven and the last two are upper bounds.

| Face | abs(EX) | √EX² min | √EX² max | abs(EX³) | EX⁴ | max abs(X) | abs(EY) | max abs(Y) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| F1 | .0165 | .171 | .203 | .0038 | .0033 | .436 | .028 | .087 |
| F2 | .0195 | .138 | .177 | .0036 | .0020 | .377 | 0 | .057 |
| F3 | 0 | .180 | .256 | 0 | .0075 | .501 | 0 | 0 |

Here |EX³| means the absolute value of the signed third moment. We explain the checks in detail.

As in axis.md, use the projected comparison polygon together with its external triangles. For a lower integral of any nonnegative function, take the polygon minus the integrals on the inward triangles, allowing excessive subtraction. The homotopy from the arcs to the chords stays in the two-sided strips. Thus outside all strips the two winding numbers coincide. Use the lower density √(gh)(1−.000003) on that smaller projection, where g,h are the two diagonal metric entries in projected coordinates. For the upper estimate use the comparison Jacobian upper bound times 1.000003 on the larger cover, including overlaps. Both refer to true area pulled back to the comparison face. The true projected coordinates differ from these by less than 10⁻⁵ after transport. This changes their L² norms by at most 10⁻⁵, and each first through fourth raw moment by at most 10⁻⁵ because the relevant powers have derivative at most one on the coordinate range through .501. For degree two we transport the norm directly.

The projected upper and signed lower regions are symmetric in the second coordinate. In orthonormal planar components X₁,X₂ at the indicated center the second moment matrices are diagonal. In a unit direction (c,d), the cubic moment on the upper region has absolute value at most max(|m₃₀|,3|m₁₂|), by factoring out c and using c²+d²=1. The quartic moment is at most max(m₄₀,3m₂₂,m₀₄) by the binomial theorem. Here m_ij integrates X₁^i X₂^j, with the normalization applied after integration. Compute the mixed moments by the half sum of powers of X₁+X₂ and X₁−X₂ in unscaled coordinates and then insert the metric factors. For signed first and third moments add the difference between total upper mass and the lower area bound times the radius to the same power. Indeed the upper measure dominates the pushed-forward area measure. This bounds what could be lost by imposing the unknown true domain. Central symmetry on F3 kills odd moments exactly. All these integrals use the simplex power identity in axis.md.

For Y use the height bounds proved there. Its mean on F2 vanishes by the symmetry interchanging the barrels. To bound the F1 mean let Z be the actual surface position measured from the twelve-faced site, let H=Z·N and U its tangential component in the reference plane. The twelve equal cones in this chamber each have volume 1/12, so ∫ Z·n=1/4 on the face. Write δ₁ for the right side of (2) divided by 24 l area_F1. It bounds E|n−N|² there. Since |H|<.67,

    |E H−1/(4 area_F1)| ≤ √(E|U|²) √δ₁ + .67 δ₁/2 .

This follows by separating the tangential and normal terms and using 1−n·N=|n−N|²/2. The projected upper cover supplies E|U|², including its change of origin. Subtract √5/4+.014 to obtain the bound in the table.

### 1.3 A nearly longitudinal volume test

The total centered volume flux is a linear functional W on the ambient direct sum of wall L² spaces. Its squared norm at k=rθ equals

    ||W||²=Σ area_f · 2[1−cos(r θ·d_f)] .

Write D₀=Σ area_f l²/3. If A is the weighted sum of first-coordinate fourth powers of the site jumps and B that of the products of the first two squared coordinates, the fourth moment in any direction is at least min(A,A/3+2B). This follows by the signed-permutation expansion A Σ θ_j⁴+3B(1−Σ θ_j⁴). Use the alternating expansion of the cosine through its sixth power, valid for |r θ·d_f|≤1.415√1.5. The positive reduction from the quadratic coefficient is at least (1/12−1.5·1.415²/360) times that fourth moment. The constants in orbits.py give

    ||W||² ≤ r² D₀ (1−.05 r²),             64/(s D₀) > .990.

In the volume integrals use coordinates x relative to each chamber's site. By cubic symmetry the mean of (θ·x)² over all eight unit volumes is the total integral of |x|² divided by 24. To compute that integral use div(|x|² x)=5|x|². On a wall pair the two contributions before division by five combine into

    (|z|²+l²/4) d_f·n + 2 (z·d_f)(z·n),

where z is position from the site midpoint. If the tangential part of z has RMS at most b and its normal part magnitude at most c, the wall average is at most l(l²/4+b²+3c²+2bc ε), with ε the normal cone slope. The upper planar integrals with origins shifted back to the site midpoint give b. The height bounds give c. The resulting mean over the eight volumes is less than .086.

Gauss' formula now gives |W(Tθ)|≥8r(1−.043r²). A field w with C_k w=0 has squared projection on Tθ at most

    [1−.990(1−.043r²)²/(1−.05r²)] M(w) ≤ ℓ(t) M(w),
    ℓ(t)=.010+.04 R² t² .                                                (4)

This uses the angle between the functional W and the mass unit vector Tθ/√s. In particular we account for the volume row that becomes identically zero at zero phase.


## 2. Exact reduction of the low frequencies

In the periodic gauge write

    Q_{rθ}(v) = Q₀(v) + r L(v,v) + r² B(v),
    B(v) = ∫ (1−(n·θ)²) |v|² .

Here L is the Hermitian first-order form in continuum.md. Inversion negates L and preserves all the other single forms. Normal translations are odd. Even and odd parity of outward speeds always refer to the geometric symmetry transporting chambers, with orientation changes when a fixed ordering of labels is reversed.

### Combining the primitive sectors

Let e be periodic and even under inversion. Let o be periodic and odd. The Γ estimates in axis.md Section 1 and two extra calculations give

    Q₀(e) + .55 ||C₀ e||² ≥ .519 E(e) + 1.196 M(e),
    Q₀(o) + .70 ||C₀ o||² ≥ 2.65 [ M(o) − M(Π_T o) ].                 (5)

The projection is onto all translations in the mass norm. The three two-odd blocks have zero pressure dimension, and the three-odd block has the stronger 3.40 bound. For the zero-odd block center.py uses reserve .52, shift 1.460, finite price .5, true price .55 and mass allowance .055. For the three single-odd blocks the respective choices are .00002, 2.775, .65, .70, .102. The remaining interpolation error allowance f is .5 in both cases. The nonpositive index bound subtracting the auxiliary variables is zero and one per sector respectively. As at the primitive endpoint in axis.md the translation kernel places the latter bound on the mass complement. At Γ both gradient and flux terms respect the orthogonal splitting into the eight reflection characters, so the estimates add.

For k≠0 and C_k v=0 remove only the transverse translations by writing

    v=e+i o+T a,        θ·a=0,          o ⟂_M {T b : θ·b=0} .

Here e,o and a may all be complex. Multiplication of the odd component by i is just a convention. Put w=e+i o. Since C_{hθ} T a=0 for every real h by Gauss' formula, w obeys the same volume equations at r. Thus (4) gives M(Π_T o)≤ℓ(t) M(w).

### The even part after eliminating translations

Let Z(b)²=B(T b)=s−D(θ,b) for a unit transverse b. Define

    A_e = Q₀(e) − sup_b |L(e,T b)|² / Z(b)²,       A_o=Q₀(o).

The supremum uses all complex transverse unit vectors. The cancellation in acoustic.md (F), using the common conormal component on each triple and the zero sum of the three cyclic traces, gives

    |L(e,T b)| ≤ √[(s/2−D) E(e)] + √[J(a) M(e)].

In this formula a denotes the scalar mixing parameter in (3). For η=.518 put g=η(s−D)−(s/2−D). It is positive. Completing a square in √E shows that the squared ratio in the definition of A_e is bounded above by

    η E(e) + η J(a) M(e)/g.

For a=0,1 the estimates from (2) and (3) give 1.196−η J(a)/g > 1.01. Because the denominator is bounded below by a positive affine function of a and J is affine, the two endpoint comparisons suffice. Use (5) to conclude

    A_e + .55 ||C₀ e||² ≥ 1.01 M(e) + .001 E(e).                       (6)

### Transporting a mixed term without estimating it

Minimize Q_{hθ}(w+T b) in the transverse translation b. Its value F_h equals

    F_h = A_e + A_o + h J₁(e,o) + h²(B_e+B_o),
    B_e = B(e),       B_o = B(i o) − sup_b |B(i o,T b)|²/Z(b)².

Indeed L vanishes between odd fields, B between opposite parities, and Q₀ kills translations. Completing the square in b subtracts the dual squared norm, in the metric B on transverse translations, of L(e,T·)+h B(i o,T·). Its cross term and the cross term on e,i o give one real bilinear expression J₁ in the underlying real spaces. This holds for positive h, and the reduced expression extends to zero. The bounds B_e≤B(e) and B_o≤B(o) are all that will be needed.

Choose

    u=.201+1.002t−.203t²,    v'=t/u,       j=1−u²,        k'=1−v'² .

Both weights lie in [t,1]. Since u v'=t,

    F_r(e,o) = F_R(u e,v' o) + j A_e + k' A_o
         − R²[(u²−t²) B_e + (v'²−t²) B_o].                           (7)

The exact mixed term cancels even where a Cauchy bound for it would be too costly. By (Z) applied at the minimizing transverse translation, F_R is bounded below by .21[u² M(e)+v'² M(o)] minus .58 times the squared flux of u e+i v' o at Rθ. In fact the minimizing translation is orthogonal to those components for M and has zero flux at that phase.

### A sufficient inequality on unrestricted parity components

For clarity write C_h for C_{hθ}. Let P₊,P₋ be the orthogonal projections of chamber vectors to the even and odd inversion parities. In the marked order inversion fixes labels 0,1 and exchanges 2 with 3, 4 with 5, 6 with 7. Put U w=u e+i v' o and U' = u P₊+v' P₋. Define two differences

    D w=(C₀−C_r) w,                 H w=C_R U w − U' C_r w.

On the true kernel these are C₀ w and C_R U w. Off the kernel they give a useful extension having small squared norms. Set

    b₀=R²(u²−t²),      b₁=R²(v'²−t²),
    d₀=1.01 j+.21 u²−b₀−2.65 k' ℓ(t),     d₁=2.65 k'+.21 v'²−b₁−2.65 k' ℓ(t).

It is enough to prove for all periodic e,o of the specified inversion parities, with **no volume or translation restriction**, that

    G(t,θ) = ∫ [(d₀+b₀(n·θ)²)|e|² + (d₁+b₁(n·θ)²)|o|²]
        − .55 j ||P₊ D w||² − .70 k' ||P₋ D w||² − .58 ||H w||²
        ≥ .0001 [ M(e)+M(o) ].                                         (8)

Substituting the actual w in (8), equations (4)–(7) then give F_r ≥ .0001 M(w)+.001 j E(e). The extension in (8) is important for interpolation. The same w may be tested at all the grid points, even though the volume kernels change.

## 3. A matrix of wall integrals

### The sixteen coordinates

Let Φ be the map with components √(.55j) P₊D, √(.70k') P₋D and √(.58)H. Take the even and odd parts of its chamber outputs in a real orthonormal basis, dividing the odd components by i. The five even coordinates are the two single labels and the three normalized pair sums. The three odd coordinates are normalized pair differences. For one incidence with scalar site-relative position x projected on θ write c=cos(r x), h=sin(r x), C=cos(R x), H₁=sin(R x). The rows before the incidence signs, the three square root weights and the pair factors are

| Output | on e | on o |
| --- | --- | --- |
| D even | 1−c | h |
| D odd | −h | 1−c |
| H even | u(C−c) | u h−v' H₁ |
| H odd | u H₁−v' h | v'(C−c) |

For example exp(i r x)(e+i o) has even part c e−h o and odd part i(h e+c o) after applying chamber inversion. This calculation is linear over the complex numbers. The opposite incidence uses the negative of the same rule with its own chamber-centered x. Sum both contributions, including any repeated coordinate. Each entry of Φ is now represented by a pair of real functions on walls. These formulas on the parity subspace extend by the same functions to all pairs of square-integrable fields. An upper bound on that larger space is sufficient.

At a sampled parameter subtract a positive interpolation allowance L from d₀,d₁. On each wall use the lower bound

    γ = [max(0, z−ε d)]²/(1+ε²),       z=|θ·N|,      d=√(1−z²),

for (n·θ)² by the graph cone. Set a_s=d_s+b_s γ−L for s=0,1. We check that these are positive and that the matrix

    Σ_f Σ_{s=0,1} (1/a_s) ∫_f Φ_s Φ_sᵀ                                 (9)

is dominated by the identity. Here Φ_s denotes the sixteen row functions on the corresponding input, written as a column. This is the squared norm test for the adjoint from the sixteen-dimensional output, after weighting each input by √a_s. It gives G≥L M(w). The matrix uses the difference of the two chamber charges on each face before squaring. Estimating all incidences separately loses the required margin.

### A finite upper matrix for one wall

On a face put ζ=θ·(position−y_f). The site coordinates in the rows above are ζ+l₁ and ζ+l₂, with l₁ and l₂ equal to the common projected center displacement plus and minus θ·d_f/2. For a nonnegative tangential magnitude d and normal magnitude z as above, use the moment table of Section 1.2. Denote its eight numerical entries by a,l,h,c,q,p,b,H respectively. With y=z H, define

    m₁=d a+z b,    m₂=(d h+y)²,    n₂=max(0,d l−y)²,    ρ=d p+y,
    m₃=d³ c+3(d h)² y+3(d h)y²+y³,
    m₄=min(m₂ ρ², d⁴ q+4d³ y h√q+6(d h)² y²+4d h y³+y⁴).

Then |ζ|≤ρ, |Eζ|≤m₁, n₂≤Eζ²≤m₂, |Eζ³|≤m₃ and n₂²≤Eζ⁴≤m₄. This follows by expanding, using the L² triangle inequalities, Jensen and E|X|³≤√(EX² EX⁴). Absolute moments of higher order k are bounded above by m₄ρ^(k−4). On F3 use zero for every odd signed moment. By Cauchy–Schwarz the three radius bounds are all ≤.501.

Replace each trigonometric function in its displacement ζ by its Taylor polynomial through degree seven at zero. For a vector of eight monomial coefficients x, the exact averaged squared polynomial is x* M x, with M_ij=Eζ^(i+j) for 0≤i,j≤7. Use the following real symmetric upper matrix U. Take the upper bound on the diagonal, including M₀₀=1. At every i<j put the midpoint of the interval for M_ij. The interval is symmetric about zero at odd orders. At even orders it runs from the lower to the upper bound, using lower zero beyond order four. If the half-width is δ, add δ ξ_j/ξ_i to diagonal i and δ ξ_i/ξ_j to diagonal j with

    ξ=(100,300,250,140,50,20,7,2).

The elementary inequality bounding 2δ|x_i x_j| proves U≥M, also for complex x. All contributions to each diagonal accumulate. The finite version of (9) adds the two congruences of these upper matrices with the polynomial coefficients times upper area divided by a_s. It uses .43802, .30524 and .55261 for the areas. Integrating a squared polynomial against an upper matrix gives a nonnegative quantity, so these excess areas are harmless. The Taylor and integer allowances are quantified below.


## 4. Arithmetic at a sampled parameter

All decimals in the proof designate rationals. The code directions.cpp uses signed fixed point with denominator S=2⁴⁶. Denote its unit by ε₀=1/S. The signed shift for a negative product is checked at compile time. Products to be shifted use signed 128-bit integers. A square root proposed in binary64 is always checked and adjusted by integer comparisons. The estimates here pertain to the actual rational grid parameters, not to an assumed real-valued evaluation of the program.

### Coefficient errors

Here are explicit bounds in units ε₀. In multiplication of two quantities whose true and computed magnitudes are bounded by A and B respectively for the two factors, and whose errors are x and y units, it suffices to use Bx+Ay+1. Integer division by a positive integer d costs at most one unit in addition to the divided error.

* The angular parameters are θ=(m,i,j)/√(m²+i²+j²) for integer m=36 and 0≤j≤i≤m. The floor of the denominator at scale S is checked by squaring. The component errors are below three units. The signed dot product with the site jump costs fewer than 13 units. For z and d in the moments, use squared projections that are ratios of integers, taking both roots directly by exact comparisons. Thus both errors are below one unit, including at parallel directions. For the normal lower bound use the lower z, the upper d obtained by adding one unit, and an upper slope. Subtract a unit after the product, clip at zero and round the positive denominator upward. This gives γ from below.
* For the center displacement, the signed ratio giving θ·N has error below 65 units. Its absolute value is checked against the root and its sign follows from the site dot product, or one can use the 13-unit bound before dividing by the length ≥1. The tangential term has error below ten units by the displayed site formulas. The two center arguments l₁,l₂ have errors below 40 units. A Machin alternating sum in radial.py puts R between 1.4137166941154 and 1.4137166941155. Its fixed-point replacement has error below ten units.
* At t=a/112, t,u,v' have errors below 1, 8 and 60 units by the polynomial for u and u≥.201. The code sets u=1 exactly at the end. The squared weights j,k' have errors below 122 units and r has error below 15 units. In the price calculation the scalar under the root has error under 130 units. Each nonzero computed root is above .04, and the zero cases at t=1 are exact. The difference of squares then gives root error below 3,300 units. For the denominators, the errors on b₀,b₁ are below 400 units and the errors on d₀,d₁ including the longitudinal loss are below 2,000 units. For example R² has error under 31 units, ℓ under 12 units, and k' times ℓ under 135 units. Using the computed lower γ never increases a denominator before rounding. With the final subtraction of 10⁻⁷ and the rounded-up interpolation loss the evaluated denominator is safely below the stated a_s. The program checks that each evaluated denominator exceeds 1/32.
* For the wave routine the phase error is below 100 units and the magnitude of its real argument is below one. Successive signed terms of exp(i x) have errors below 210 units, by the recurrence multiplying by the argument and dividing by the order (the first term has error below 103). The series through degree 18 has trigonometric remainder at most 1/19!, less than one unit, so the real and imaginary initial entries have errors below 2,200 units. The displaced polynomial coefficients through order seven then have errors below 4,000 units, by the recurrence multiplying by frequency of magnitude below 1.415 and dividing by the order. Their true magnitudes are below 1.42. Taking two terms with coefficients at most one, and then the root price and incidence sign, costs fewer than 30,000 units per entry. Indeed before the root the error is below 8,200 units, and the root error multiplies a difference below three. This includes the pair normalization by a square root of half the squared price. We use absolute error 5·10⁻¹⁰ and the checked magnitude bound three for each computed entry.

For the moment computation, a value from the table is truncated with error at most one unit. Products zH, d h and d l have errors at most three. The first-moment bound and radius each cost at most six, the second-moment endpoints at most 13. The square root of the fourth moment bound has error below 14 units since the tabulated values are at least .002. In the fourth-moment formula the errors in the five terms are bounded respectively by 10, 120, 96, 64 and 20 units. For example in the second term use 3 for d h, 3 for d², 3 for zH, 14 for the root and one per further product before multiplying by four. In the third term the two squares each cost seven and the product one more. The cubic bound takes fewer than 100 units, and the other fourth-moment candidate takes fewer than 30. All these intermediate factors before integer binomial multipliers have magnitude at most one. The minimum, then at most ten further multiplications by the radius, give errors below 400 units for every moment bound. Taking midpoints and half widths costs at most 401 units. The largest Young ratio is 300. Adding the eight contributions costs less than 2,000,000 units per entry. Since eight times this bound is below .000009, adding .00001 to each computed diagonal gives an upper matrix in quadratic-form order, including the rounding of the addition.

### The matrix comparison and Taylor tail

Use the guarded moment matrix just obtained as an exact dyadic matrix. The program checks that the sum of the absolute values of its entries is below eight. Replacing a pair of exact coefficient rows by computed rows changes a compressed entry before area weighting by at most

    7·8·(5·10⁻¹⁰)+256 ε₀ .

Here the first factor seven bounds the sum of the two entry magnitude bounds and the second eight is the entry sum. The first matrix product rounds at most eight terms per coordinate. The final dot product uses at most eight products with entries below three, costing at most 200 units together. Weighting by area divided by the lowered denominator has error below 100 more units per contribution, since the unweighted product has magnitude below 80. Use the exact rational upper areas in this comparison. Their downward fixed-point rounding also changes the area-to-denominator ratio, by at most 32 additional units, so one may charge **3,000** units per term for both weight roundings. The test in radial.py includes this larger charge. For either input field an entry has at most four contributions per face from repeated pressure coordinates. The total upper area is less than 22 and the denominator exceeds 1/32. Thus the per-entry error is below .0003. Every integer product before shifting is bounded by the stated ranges. For accumulation, the previous absolute entry is checked below 1,000 and each summand below 80·20. All values fit in signed 64 bits at scale S.

For the resulting 16 by 16 matrix W, the code verifies positivity of floor(.98 S) I−S W by sixteen lower Schur steps. Each integer division toward zero is followed by a subtraction of 16 on the remaining diagonal, more than the row error. Checked strictly positive pivots imply positivity. This bounds the exact polynomial matrix norm by .98+16·.0003<.996².

Finally the pointwise Taylor errors are bounded by .71⁸/8!<.00000161 since .501 R<.71. Each of the sixteen components is a sum of at most four such terms per field with multipliers of magnitude at most one. The two fields, upper area 21.3 and inverse mass weight at most 64 give squared Hilbert–Schmidt error bounded by

    2·16·4²·.00000161²·21.3·64 < .003² .

The operator norm is at most .996+.003<1 by the triangle inequality. Thus (9) holds at every tested parameter. No bound on an eigenvalue computed by a floating eigensolver is used.

## 5. Continuous interpolation

It remains to control the norm-one field w between nodes. Normalize M(w)=1 and keep its two parity components fixed. The directional second moment operator on a chamber is bounded by the identity. Indeed (2) in axis.md holds on the axes and all mixed moments vanish by the transverse reflections fixing the chamber. If y denotes the vector from a chamber site, then |y|≤1.02. By Cauchy–Schwarz and two incidences, differentiating C_{rθ} in t has operator norm at most D=2.001 and its second derivative has norm at most F=2.89. These use √2 R and √2 R² ·1.02. Below we use R≤1.414 for the rational bounds.

Parametrize a sector of directions by θ=(1,x,y)/|(1,x,y)|, 0≤y≤x≤1. Both variables have first partial derivative of θ of norm at most one and pure second partial of norm below 1.16. In fact the squared second norm is at most (1−s²)(1+3s²)≤4/3 for the corresponding normalized component s, by differentiation. Thus C_{rθ} has pure angular second derivative at most J t with J=1.16D+F. No mixed derivative is required. Symmetry handles the other directions.

Here are details of the scalar estimates encoded by radial.py. On a radial interval [a,b] let W be an upper bound for max(u,v'), and W₁,W₂ upper bounds for the absolute first and second derivatives of either weight. Use monotonicity of both weights and differentiate v'=t/u to obtain derivative (.201+.203t²)/u². In this paragraph primes on other functions denote derivatives. Let c_i, i=0,1,2 bound the operator norms of the coefficient P=.55 j P₊+.70 k' P₋ and its derivatives. The expressions in the code use the endpoint ranges of the weights and the product rule. Put

    g=D b,    h=D[(1−a)W+b max |u−v'|] .

Then ||D w||≤g, where D w denotes the difference map of Section 2, and ||H w||≤h. To see the second, write H=(C_R−C_r)U+C_r U−U' C_r. The last difference consists of the two parity-switching sine blocks multiplied by ±(u−v'). Their combined norm is at most D t |u−v'|, since each switches to the other output parity and |sin(r x)|≤r |x|. The upper bounds for the second angular derivatives of the two maps are J b and W J(1+b). The second radial derivative of H has upper norm

    h₂=D(1+b)W₂+2D W₁+W F ,

by subtracting the identically zero C₀U−U'C₀ before differentiating.

For the cost −〈D w,P D w〉 use only the upper second derivative. The term with the squared first derivative and P is nonpositive. This costs at most 2 c₀ g b J in either angular variable and c₂ g²+4c₁gD+2c₀gF in radius t. For −.58||H w||² the analogous costs are 1.16 h W J(1+b) and 1.16 h h₂. For the positive mass terms in (8) the angular cost is bounded by 2(1+1.16)R²(W²−a²) by the second derivative of (n·θ)². For a weight q=u or v' and corresponding constant c=1.01 or 2.65 the radial part before the common loss is

    c+(.21−c)q²−R²(q²−t²)(1−(n·θ)²).

Its second derivative is at most 2R²+2(c−.21+R²)|q q''|. This uses nonpositivity of the coefficient on the squared first derivative. Add 2.65 times an absolute second derivative bound for k'ℓ. The sum of these estimates yields upper second derivative bounds A in either angular variable, B in t, on the entire radial interval.

Use m=36 equal angular steps in each coordinate and n=112 radial steps. At each sample take L to be .0001 plus the larger adjacent interpolation charge A/(4m²)+B/(8n²), rounded up at scale S. Apply the scalar interpolation inequality of zone.md in all three coordinates. Where a square overlaps the line x=y one may use both orderings, since the bound on **every** parity input holds also at the reflected vertices. Inversion commutes with the cubic operations up to a period. The 703 distinct angular vertices and 113 radial vertices thus control the full parameter set. This proves (8).

## 6. Restoring the translations

Let a* be the minimizing transverse translation for w in Section 2. For 0<t≤.98 one has j≥.02. Write X=√M(e), Y=√M(o). From (7)–(8), (6) and the exact completed square,

    Q_k(v) ≥ .0001(X²+Y²)+.00002 E(e)+(s/2)|r(a−a*)|² .

The minimizer is the metric dual in B of −L(e,T·)−rB(i o,T·), divided by r. By (3) and B(Tb)≥s/2 for transverse unit b,

    √s |r a*| ≤ 1.42 √E(e) + .43 X + 2.01 Y .

Indeed √s/√B(Tb)≤√2, the symmetric gradient coefficient has norm at most √B(Tb), the squared shape term is at most .32, and √2 R<2.01. By mass orthogonality and weighted Cauchy–Schwarz,

    r² M(v) ≤ [R²/.0001+1.42²/.00002+(.43²+2.01²)/.0001+2] Q_k(v)
             < 200000 Q_k(v)

for any nonzero field. For .98≤t≤1 interpolate directly using the unreduced identity Q_{rθ}=(1−t)Q₀+t Q_{Rθ}−R²t(1−t)B. The zero-phase estimate (5) implies Q₀≥−.70 ||C₀||² as a form. The physical endpoint cost is bounded by (Z). The fluxes there have norms at most 2.001 t and 2.001(1−t), respectively, for a unit-mass constrained field. The lower mass coefficient exceeds .10. For |q|≥.9, (Z) on the true volume kernel gives .21, and |k|²≤3(π/2)². At k=0 the claim follows from (5) or acoustic.md. This finishes the conditional proof.

### Checks and their scope

The entry point `python3 -B verify.py --group smooth` replays the finite comparisons and checks recorded transcripts. The mathematical argument in this note is needed to interpret those tests. The checks do not verify the external local enclosures, the existence of the smooth equilibrium, a nonlinear result or an area comparison against a different foam. The integers test a sufficient condition. If a future version of the enclosures fails these tests, failure alone would not exhibit a negative physical direction.

