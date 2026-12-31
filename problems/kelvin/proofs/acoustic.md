# The translation singularity can be removed quantitatively

## Conditional theorem

Use the continuum Jacobi form, genuine equilibrium, orientation and geometry inputs in double.md. Use also the gradient distortion E*≤(1+g_d)E₀ from item 2 of double.md and the rounded geometric hypotheses below. Our conclusion holds for **every** physical wave vector k in the punctured ball 0 < |k| ≤ 0.016, including irrational directions. On compatible complex normal speeds satisfying the eight linearized volume constraints per character,

    Q_k(v) ≥ 0.001 |k|² M(v).                                             (A)

The convention is that v is periodic and the physical speed is exp(i k·x)v. M is surface L² mass on one primitive cube, E the untwisted surface Dirichlet energy, and Q the singly counted true second variation with its pressure multipliers. In reduced frequency q with k=πq/2 this contains 0 < |q| ≤ 1/100. A single axial wave of at least 200 primitive blocks is included. This is linearized stability of the smooth cluster in a whole neighborhood of Γ, conditional on the specified inputs. Arbitrarily large periods also allow higher harmonics and arbitrary combinations. A gap at an intermediate frequency is not ruled out.

### Rounded inputs

We state explicitly the geometry used beyond the comparison hypotheses. These inputs concern [Jeong v2, §2](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/02_goal_a_existence.tex). This argument does not certify his equilibrium construction. The assumptions are loose to separate the estimates from fine digits.

* Require the actual Plateau complex to have the cubic signed permutations with the prescribed translation parts and central inversion, the indicated disk faces, the 120-degree meeting condition on open edges, tetrahedral tangent cones, and the regularity for the Jacobi and Gauss–Bonnet identities. It suffices to have smoothness away from the tips, charts C¹ up to the tips with square-integrable second derivatives and integrable edge curvature. Use pressure difference of magnitude at most 0.17, including only one curved face orbit F1 with nonzero mean curvature sum. The pinned pressure coordinate is the sixth four-limb entry of the [surrogate](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json), as used by the [bulk program](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/cert/c1_bulk_residual_and_area.py#L69). The program wave_constants.py includes those four dyadics and a 5·10⁻⁸ allowance.
* Assume the total physical interface area P is in [21,21.3]. The areas on F1, F2 and F3 combined over their respective orbits are ≥10, ≥7, ≥3. Assume the F1 area is ≤12. These are the rounded consequences of the quoted face areas about 0.43801, 0.30523 and 4·0.13815, multiplicities 24,24,6 and relative perturbation under 0.000003. Each cell has area ≤6, also verified from J₊ plus the relative perturbation. Require that every point in a chamber lies at distance at most 1.02 from the site marking that lift.
* On F1 and F2 assume the normals lie within angles arctan(0.111) and arctan(0.176) of the reference normals up to sign, respectively the normalized signed permutations of (1,0,2) and (−1,2,−1). The hexagons have axial normal. These are relaxed versions of the graph bounds 0.11 and 0.175 and the first-derivative perturbation in §2. The distance bound above can also be read off from the coning estimates there. Projected distances to site feet at the center geometry are below 0.49 and 0.504. By subtracting support at the other site, normal separations from a site are at most √5/2−0.404+0.11·0.49 and √(3/2)−0.456+0.175·0.504. The analogous same-side support bound excludes negative heights along the direction toward the other site. For the flat hexagons use height 1/2 and radius at most 0.66. The position errors are below 10⁻⁵ and the cones fill the chambers.

## 1. A periodic estimate with two reserves

Write C for the vector of signed, unnormalized outward integrals over the eight marked chamber boundaries. Put

    η=0.564,   m=0.549,    G(w)=η E(w)+m M(w),    T a=n·a.

Here n is the oriented unit normal. The claim needed is

    Q₀(w)+||Cw||² ≥ G(w)  whenever w ⟂_G range(T).                      (B)

This uses a different computation from double.md. Reserve 0.565 of the original comparison gradient energy E₀ **before** minorizing the tensor on each triangle. That is, reduce w in the local formula there by 0.565 and recompute all Young parameters and residuals. In this paragraph E₀ and M₀ denote the welded comparison energies of double.md. The rational program acoustic.py checks the resulting k_CR<0.001. At the primitive phase use mass shift λ=0.57, penalty 1/2 on squared approximate flux. Eight reflection tests give nonpositive index at most three after subtracting eight auxiliary coordinates. The local moment and sign procedures are the same as those proved in double.md.

For an unrestricted periodic test the previous flux error now gives

    ||C_h v_h|| ≤ ||Cw|| + √(Γ k_CR ℛ) + D₀ √M₀,
    D₀=(1+j)√D+j√Γ,       Γ<11,    D<0.009.

Bound the squared right side by twice the first square plus four times each other square. Including the penalty costs ||Cw||²+fℛ+dM₀ with f=2Γ k_CR and d=2D₀². Off a subspace of at most three excluded dimensions,

    Q₀(w)+||Cw||² ≥ (0.565−e_g) E₀ + [λ/(1+λ k_CR/(1−f))−d−e_m] M₀.

On the left Q₀ is the physical untwisted form. The subscripts on the right refer only to the material comparison. Dividing by the respective upper metric distortions gives more than η and m. The true pressure-augmented form on the left annihilates translations in both slots. On a subspace of codimension at most three it dominates G, so that subspace is disjoint from the three-dimensional translation space and is an algebraic complement. Given w orthogonal to translations for G, add an appropriate translation to reach the good subspace. This can only increase G. This proves (B), without an assertion that the comparison matrix itself has a translation kernel. This distinction is essential.

## 2. Geometry supplies the coupling constants

Let S be the shape operator extended by zero in the normal direction, with either common sign convention consistent with n. Total squared curvature satisfies

    ∫ |S|² ≤ (0.17)² 12 − 2 [108π − 276 arccos(1/3)] < 1.26.         (C)

Indeed the trace squared is the squared pressure jump. The Gaussian curvature integrates to the bracket by Gauss–Bonnet on 54 disk faces. Along each triple line the three geodesic curvature terms cancel by conormal balance. The 276 corners have interior angle arccos(−1/3) from the tetrahedral cone. For a nonsmooth tip, remove a small disk in a regular material chart. The integral of the quadratic curvature density in the disk tends to zero. The boundary turn tends to the polygonal exterior angle with the appropriate orientation. To justify the last assertion, use the tangent-plane graph near the tip, with a continuous derivative tending to zero after subtraction of its tangent. On a sequence of radii ρ tending to zero, ρ times the integral of the squared second derivatives on the circular arcs tends to zero by coarea. The total connection error on each arc tends to zero by Cauchy–Schwarz, the projected turns are the ordinary circular turns, and the endpoint tangents converge. The two new corners and this circular turn give exactly the original exterior angle in the limit. Contributions along deleted edges vanish by the integrability assumption.

Cubic symmetry gives M(Ta)=s|a|² with s=P/3 in [7,7.1]. Similarly E(Ta)≤0.42|a|² by (C). For real unit θ and b perpendicular to θ (possibly complex),

    ∫ |θᵀ S b|² ≤ 0.32 |b|².                                          (D)

To see it, view S as a vector in the symmetric matrices with the Frobenius norm. The positive operator obtained by integrating S tensor S has trace less than 1.26. Sign changes separate off-diagonals and permutations give identical scalar actions on their three-dimensional span. The diagonal block is constant on and off its diagonal, so it acts by a scalar on the traceless diagonal plane. On all traceless matrices the norm is therefore ≤1.26/2. Contracting against sym(θ tensor b), of squared norm |b|²/2, proves (D).

A fourth moment of the normals gives a useful additional margin. For real perpendicular unit θ,b,

    D(θ,b) = ∫ (n·θ)²(n·b)² ≥ 1/2.                                   (E)

Signed coordinate symmetry reduces this form to a constant plus a multiple of Σ θ_j² b_j² on these pairs. The latter ranges from zero to one half, attained by a coordinate pair and the two orthogonal face diagonals. For a coordinate pair the integral equals ∫(1−Σ n_i⁴)/6 by permutation symmetry. On F1 and F2 the largest squared coordinate is ≤0.89 and ≤0.83 respectively by the angle caps. For example the worst bounds are (2+0.111)²/[5(1+0.111²)] and (2+√2·0.176)²/[6(1+0.176²)]. For a maximum ≤t with t≥1/2, the fourth sum is ≤t²+(1−t)². The two curved orbits alone give more than 1/2. For the diagonal pair, the axial faces give at least 3/6. Real and imaginary parts give the complex integrand (n·θ)² |n·b|² and lower bound |b|²/2. Bounds (C)–(E) require only aggregate geometry, even though S can be unbounded near a tip.

## 3. The exact cancellation in the first jet

Use the forms of continuum.md on the true surface. Define B(u)=∫|P_f θ|² |u|², with P_f tangential projection. For unit transverse b let Z²=B(Tb)=s−D(θ,b). The two pieces of

    L(w,Tb)=i ∫ [ (∇ w̄·θ) (n·b) − w̄ (θ·∇(n·b)) ]

cannot be costed by an unrestricted vector Cauchy inequality in the first term. The following identity removes a skew part exactly:

    ∫ ∇ w̄ · [(n·b) P_f θ − (n·θ) P_f b] = 0.                      (F)

The bracket is tangent and divergence free. The derivative of n is symmetric and the two mean-curvature terms cancel. On a triple line take cyclic orientations. The conormal component is (n_i·b)(η_i·θ)−(n_i·θ)(η_i·b), identical for the three films since n_i cross η_i is the same signed unit tangent. The trace sum of w vanishes. At tips integration by parts is justified by the bounded field, facewise Sobolev regularity and the standard trace formula on Lipschitz faces. Artificial joins cancel. This proves (F).

Consequently replace the first coefficient by its symmetrization with a factor 1/2. Its squared L² norm is s/2−D(θ,b)=Z²−s/2 by expansion. In particular s/2≤Z². For all transverse b, by homogeneity and (D),

    |L(w,Tb)| ≤ 0.955 √G(w) √B(Tb).                                    (G)

For unit b the squared ratio is at most [(s/2−D)/η+0.32/m]/(s−D), decreasing in D for the indicated s. At D=1/2 it is fractional linear in s. Both endpoints of [7,7.1] give a value below 0.955². For the longitudinal direction the less precise bound |L(w,Tθ)|≤3.67 √G(w) follows from s≤7.1 and E(Tθ)≤0.42.

## 4. Resolving volume and acoustic phase simultaneously

Write k=rθ with 0<r≤0.016. Use the unique decomposition

    v=w+T(b+cθ)/r,    w ⟂_G range(T),    θ·b=0,

and split w=e+o into its even and odd parts under inversion. Here parities include the orientation change if the chosen face labels reverse. Outward normal speeds transform by simply transporting the scalar to the image chamber. T is odd, so L couples opposite parities only. B, M, E and Q₀ are diagonal in parity. Let X=√G(e), Y=√G(o), Z=√B(Tb).

Multiply the perturbed flux equation of each chamber by the phase referring it to its site s_i. With y=x−s_i on that lift, the exact equation is

    ∫_∂E_i exp(i r θ·y) w_out + i c ∫_E_i exp(i r θ·y) = 0.

The translation term is Gauss' formula, since T b has zero normal flux in this phase. Sum the equations. At zero phase the first integrals sum to zero. For e the sum of their linear terms also vanishes by inversion around the origin sending the marked chamber lifts to other site-centered copies. On each lift |y|≤R=1.02. Using |exp(it)−1|≤|t| and |exp(it)−1−it|≤t²/2 gives

    |c| ≤ [√96 R/(8(1−r²R²/2))] r (√M(o)+(rR/2)√M(e))
        ≤ 1.71 r Y + 0.88 r² X.                                         (H)

The denominator uses the real parts of the eight unit-volume integrals. The numerator sums absolute traces over the eight chambers. Cauchy–Schwarz costs √96 because their areas are each at most six and each wall occurs twice. The first bracket is below 1.26, and its product with R/2 below 0.65.

Project the eight equations to the zero-sum subspace. Cw is already in this subspace. The constant part of the term with c drops out and the remaining vector costs at most √8 R r |c|. The change on w costs at most √12 R r √M(w). By (H), ||Cw||≤3.7 r √M(w), whence ||Cw||²≤25 r²(X²+Y²).

Expanding the form and using Q₀(Ta,w)=0 gives

    Q_k(v) = Q₀(w)+rL(w,w)+2 Re L(e,T(b+cθ))+B(Tb+T(cθ)+r w).

The first-order term on translations vanishes by inversion. The pure mass term on even w is nonnegative. By (B), (G), the longitudinal estimate, parity, and Cauchy–Schwarz,

    Q_k(v) ≥ X²+Y²−25r²(X²+Y²)−3.6rXY
             −2·0.955 XZ−2·3.67 X |c|+Z²−2Z(2.67 |c|+1.35rY).

Indeed the mixed part L(e,o) is bounded by √E(e)√M(o)+√M(e)√E(o)≤XY/√(ηm). Also √s<2.67 and 1/√m<1.35. Put U=√(X²+Z²). Inserting (H), the two terms of order r involving Y combine by Cauchy–Schwarz with coefficient below 20.1. The extra order r² loss on U² is below nine. Hence

    Q_k(v) ≥ (0.045−34r²)U² + (1−25r²)Y² − 20.1 r UY
           ≥ 0.004 (U²+Y²).

The final square completion spends 0.95Y². Finally

    r² M(v) ≤ 2r² M(w)+2s(|b|²+|c|²) ≤ 4 (X²+Y²+Z²)

by (H) and s|b|²≤2Z². This gives (A). The program wave_constants.py checks the scalar implications in rational arithmetic. The estimate applies to every sufficiently long single phase. For superpositions supported in that ball use orthogonality on a finite cover, or the Bloch integral for square-summable data. The zero-frequency kernel consists of translations under the stated hypotheses.

## What the calculation has removed

The large gap between a putative long-wave displacement and its near-zero energy does not enter the check as a fixed absolute error. The only approximate estimates act on an internal field of bounded energy. The ambient translations in the leading term are exact Jacobi fields. Formula (F) eliminates the part of the coefficient that no compatible gradient can detect. Omitting this cancellation would replace Z²−s/2 by Z² in the estimate and would not establish positivity.
