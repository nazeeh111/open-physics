# From transverse waves to changes of lattice and arbitrary slow drift

## A conditional extension

Assume the hypotheses of strain_uniform.md and selection.md with cubic symmetry, including the primitive second variation conclusions in directions.md and the regularity and distinct-label assumptions used in selection. Let V₀ be the volume of a primitive period, P₀ its singly counted wall area, and σ=P₀/V₀. Fix the additive pressure constant by

    Σ_i p_i |E_i| = 2P₀/3

in one primitive cube. Assume that the pressure is invariant under the cubic operations and that max_i p_i<σ. For Weaire–Phelan the normalized mean is 2σ/3 and the spread is bounded by .17, while σ>2.6, so the strict inequality is available. This is a result about the exact smooth reference subject to those external inputs.

**Claim.** In (S1) of selection.md allow the reference comparison marking to be F(x)=M x+u(x), with u periodic on the original cover lattice Λ, and the target torus to have periods MΛ. Allow both a change of shape and a change of determinant. Require ||M−I||, Lip(u) and the uniform local label error to be sufficiently small, independently of Λ. For each old label of the competitor G assume only the volume cap one. Additional labels are allowed. Then

    P(G) ≥ σ |det M| vol(ℝ³/Λ) + c vol(ℝ³/Λ) dist(M,SO(3))²
           + A Σ_i (1−|G_i|) .                                          (1)

Here P on the left counts physical interfaces once on the target torus. Constants c,A>0 are uniform. Equality of the area density with the reference requires rigid motion of that labelled partition up to null sets. In particular the area density cannot improve under a sufficiently small shear together with collective relaxation and the indicated local topology changes. The first term alone gives the desired comparison with a differently sized box.

On the lift choose **any** map F=Id+u of the ambient space with sufficiently small Lipschitz seminorm of u, without requiring u to be bounded or sublinear. Let a finite or countable partition with the old label caps and possibly new labels satisfy (S1) in unit balls throughout space for this F. Its lower limiting singly counted perimeter density is at least σ in growing balls or cubes. The comparison permits observation centers varying arbitrarily with the radius. One fixed overall rotation can also be absorbed by rotating coordinates. This result still assumes a uniform local volume neighborhood of a slowly deformed reference. It gives no lower bound of σ for an arbitrary partition far from that neighborhood.

## 1. Identifying the homogeneous response

Let H be a constant matrix and ψ a periodic ambient displacement for the primitive lattice. Use the marking x↦x+t(Hx+ψ(x)) and compare the energy in the correspondingly changing period. The first derivative of area minus pressure-weighted volumes vanishes. This holds for ψ by ordinary stationarity. For H the area derivative is the integral of tr H−nᵀH n. Signed permutations make ∫ n⊗n=(P₀/3)I and the pressure normalization cancels the result.

Write φ=ψ·n. Denote the second derivative of the pure homogeneous motion by G(H). It is the second derivative at zero of

    ∫ |cof(I+tH)n| − (2P₀/3) det(I+tH).

Here cof means the cofactor matrix mapping oriented area vectors. For a rank-one matrix H=a⊗θ with |θ|=1, the cofactor is exactly I+t[(a·θ)I−θ⊗a]. Its tangential component applied to n has magnitude |P_f θ| |n·a| to first order. The determinant is affine in t. Thus G(a⊗θ)=B_θ(Ta) in the notation of directions.md.

We assert that the full second derivative is

    D(H,φ)=G(H)+2 L_H(φ)+Q₀(φ),
    L_{a⊗θ}(φ)=∫ [(∇φ·θ)(n·a)−φ(θ·∇(n·a))].                         (2)

We work with real fields. Extend L by matrix linearity. To verify the mixed term use a sequence of physical frequencies k=rθ tending to zero through characters of finite covers, first for a direction proportional to an integer lattice direction in the cubic coordinate frame. On the lift use the complex displacement

    exp(i k·x) [ ψ(x)+a/(i r) ].

The sum of the second variations of its real and imaginary parts divided by the number of primitive blocks is the twisted Jacobi expression on φ+Ta/(i r). Indeed the full displacement is periodic on that cover, and integrating one physical modulus squared removes the phase. This applies for every such nonzero r. On the other hand the material second variation before using Jacobi's formula depends quadratically only on the derivatives of the ambient displacement. For area this follows by the cross-product expansion. For the chamber volumes integrate the determinant of the ambient map's derivative over each chamber, so this holds also for the pressure terms. After the common phase is removed, those derivatives are

    Dψ + a⊗θ + i r ψ⊗θ .

For wall area, Dψ here is the tangential derivative of the trace, and each tensor acts on the wall tangent plane. For the chamber volumes, use the ambient derivative almost everywhere in their interiors. The surface and ambient chain rules give convergence in the respective squared integrals to the corresponding derivatives of ψ+Hx, with uniform bounds for fixed Lipschitz ψ. Ambient differentiability on the walls is unnecessary. Thus their quadratic expressions converge to the desired affine second derivative. In the Jacobi expression the singular pure translation terms vanish exactly and inversion eliminates the order-one phase pairing of two translations. The limit is (2), with the sign shown because L_θ in continuum.md includes i. Coordinate rank-one matrices span the matrices, and mixed derivatives are bilinear. This proves (2) for every H and periodic Lipschitz ψ, using the Lipschitz extension established in strain_uniform.md. The expression on the right is also defined continuously on all compatible H¹ scalar fields. The corresponding chamber derivatives are C₀φ+(tr H)1 since all volumes are one.

## 2. Cubic symmetry upgrades the two shears

The affine functional defining G is stationary at the identity and invariant under left multiplication by rotations. Consequently its Hessian pairs every skew matrix with every matrix to zero. Indeed differentiate along the product exp(tΩ)(I+sH) for skew Ω. The term from the mixed derivative of the product vanishes by stationarity. Also L_Ω(φ)=0 for every compatible φ. For the gradient term this is precisely the cyclic cancellation (F) in acoustic.md, and for the remaining term it follows by symmetry of the shape operator. These facts are why the pressure normalization must be fixed before comparing lattice strains.

On the zero volume derivative kernel, summing the equations gives tr H=0 and then C₀φ=0. Work modulo translations in the periodic speeds. The primitive Q₀ is H¹ coercive on this subspace by the argument for (3) in strain_uniform.md. Define

    g(H)=min_{φ ⟂ T, C₀φ=0} D(H,φ).

The pairing L_H is bounded in H¹. Hence a unique minimizer exists there by the Hilbert space representation theorem and depends linearly on H. This definition does not require realization of every scalar field by an ambient displacement. Minimizing over a larger space is legitimate for a lower bound. The resulting g is quadratic in sym H and invariant under conjugation by all signed permutations because the reference is invariant up to shifts and the chambers are merely permuted. A translation in the space group changes an affine motion by a constant, which does not affect the derivative. In (2) the same fact is L_H(Tb)=0 by inversion.

On traceless symmetric matrices, changes of sign of the coordinate axes eliminate every cross term between off-diagonal entries or between an off-diagonal and a diagonal entry. Permutations make the three off-diagonal coefficients equal and make the diagonal quadratic a scalar multiple of squared norm on the trace-zero plane. Thus there are just two coefficients. They are tested by the two rank-one matrices

    e₂⊗e₁,       [(e₁−e₂)/√2] ⊗ [(e₁+e₂)/√2] .

Their symmetric parts are a pure off-diagonal shear and a traceless diagonal shear. Both energies are strictly positive by the resolved transverse form at r=0. Explicitly for a·θ=0 the resolved amplitude a/i and internal field φ give exactly D(a⊗θ,φ) by (2). The minimizing field obeys the zero-frequency equations. The strict resolved positivity in strain_uniform.md A.3 therefore applies. It follows that g is positive definite on traceless symmetric strains. The argument would fail without a symmetry or an additional calculation controlling every independent strain coefficient.

For symmetric H one obtains, for some p,c>0,

    D(H,φ)+p ||C₀φ+(tr H)1||² ≥ c [ |H|²+||φ−Π_T φ||²_H¹ ].           (3)

Here Π_T is the mass projection onto translations. The same compactness argument as in strain_uniform.md (3) works. With penalties tending to infinity a failing normalized sequence has a limit with trace zero, zero true flux and nonpositive D. The minimum g and primitive coercivity force that limit to be zero modulo translations. The remaining gradient then tends to zero, contradicting normalization.

## 3. Finite covers and nonlinear changes of period

Apply a rigid rotation to the target by polar decomposition, so M is positive symmetric. The new periodic displacement is the old u rotated, and distance from M to the rotations in Frobenius norm is |M−I| in this normalization. Work on the lift with H=M−I. For a small marking v(x)=H x+u(x), construct the edge and face rematching from strain_uniform.md. The displacement U now obeys

    U(x+l)=U(x)+H l       for l∈Λ .

Indeed impose this rule on the scalar trial positions through the corresponding e·H l. Every averaging, projection and extension in that construction reproduces the added constant exactly. The fixed point acts on the bounded differences from the given marking. On one cover there are only finitely many edges and the sup metric on such differences is complete. All bounds use only local differences and therefore keep the same constants. The rematched periodic remainder ψ=U−Hx on the skeleton can be extended periodically to the ambient space with small Lipschitz seminorm.

In the material Hessian split ψ into its primitive mean and the nonzero block characters. The affine cross terms see only the mean because all coefficients are primitive periodic in the derivative representation of Section 1. The pressure flux vector has the same splitting. The mean is covered by (3). On each nonzero fiber use the penalty estimate (3) of strain_uniform.md. Choose a common larger penalty if necessary. On a neighborhood of a block origin l, the affine part after subtraction of H l has H¹ normal cost at most C|H|². For the other terms use the translated Fourier choice of local constants from that note and sum by orthogonality. The rematching estimate (9) there now gives the joint lower bound

    D²J[U]+p Σ_i |C_i(n·U)|² ≥ c₁ [ vol(ℝ³/Λ)|H|² + ∫_S |D_τ U|² ] ,

for the stress-normalized pressure functional. Here C_i uses a closed chamber lift and D²J denotes the material second derivative along the changing periods, before any nonlinear volume penalty. The equivalence of block count and cover volume costs the fixed primitive volume. To retain both terms one may allocate half the lower bound to each.

Singly counted area and each chamber volume admit the Taylor estimates of strain_uniform.md D. The expansion takes place on individual lifted faces and on **closed** chamber boundaries. Subtract a separate constant vector in each pressure term as before. The additional affine component does not change either estimate. Substituting actual volume differences for linearized ones gives

    P(H')−σV−Σ_i p_i Δ_i(H')+B Σ_i Δ_i(H')²
        ≥ c₂ [ V |H|² + ∫_S |D_τ U|² ],                               (4)

where V=vol(ℝ³/Λ) and H' is the image partition on the new torus. This holds with B fixed and a marking of sufficiently small displacement seminorm. No cap hypothesis is needed at this stage.

## 4. The pressure choice for arbitrary targets

A specific shift now deals with the change of total volume. Let a=σ−max_i p_i>0, p'_i=p_i−σ and choose b>0 with 2B b≤a/2. Use the globally Lipschitz penalty ψ_b(t)=t² on |t|≤b and 2b|t|−b² outside. For any target G on the new torus let

    J_b(G)=P(Ĝ)−σV−Σ_i p'_i Δ_i(G)+B Σ_i ψ_b(Δ_i(G)).

As in selection.md, Ĝ merges all extra colors, which carry neither pressure nor penalty. For a small marked image with no extras, Δ_i lie in the quadratic range. The change of the sum of chamber volumes is exactly (det M−1)V. Equation (4) thus gives

    J_b(H') ≥ σ(det M−1)V + c₂ [ V |H|²+∫_S |D_τ U|² ] .

Select a minimizer on the new torus of J_b plus m times total disagreement with Ĝ. Sections 2–5 of selection.md apply unchanged to a contrary sequence in which m→∞ and ||M−I||, Lip(u) and the local discrepancy tend to zero at least as fast as m⁻⁵. The injectivity radii remain bounded below. In each zoom, after subtracting the local value, the comparison marking still tends to the identity. The chord and face matchings commute with shifts of the source by Λ and of the target by MΛ. A periodic extension of the difference from the comparison displacement supplies the initial affine-periodic ambient matching. Then use the rematching in Section 3. This proves existence of one fixed m and one small uniform neighborhood where every chosen H' obeys the last bound.

If Δ_i≤0, the sum of the two terms involving that label in J_b is at most −(a/2)|Δ_i|, using B ψ_b(t)≤2B b |t|. If Δ_i>0, it is at most C Δ_i. Comparing the minimum to the target value yields

    P(G) ≥ σ det M V + c₂ [V |H|²+∫_S |D_τ U|²]
            + (a/2) Σ_i (−Δ_i)₊ + m d(Ĝ,H') − C Σ_i (Δ_i)₊ .         (5)

This proves (1) and its equality implication. The clipped penalty allows the shift to be chosen by energy per volume, independently of the large linear penalty needed for the Jacobi comparison. In particular (5) is still useful on windows with excess volume confined in total to a thin boundary region.


## 5. No growth condition on the displacement in the lift

The argument is a local periodization **after** taking a macroscopic limit of the marking. Cutting the original displacement to zero near the boundary could create a large strain. Instead we cut only its difference from a good local affine approximation. Such approximations exist at almost every point of the macroscopic map.

Let Ω be a fixed unit cube or ball. Take arbitrary points y_n and lengths R_n→∞. Write F=Id+u with Lip(u)≤δ globally, δ small enough that F is bi-Lipschitz and onto. Translate the source by x_n=F⁻¹(y_n) and form

    f_n(x)=[F(x_n+R_n x)−y_n]/R_n .

These maps fix zero. They and their inverses are uniformly Lipschitz, with Lip(f_n−Id)≤δ. Pass to a subsequence converging uniformly on bounded sets to a bi-Lipschitz map f onto space. Surjectivity follows also by contraction for f−Id. Start with a sequence realizing the lower limit of the area densities. All subsequent subsequences keep this limit.

Fix η>0 small and use differentiability almost everywhere of f. In f⁻¹(Ω) one can select finitely many disjoint open cubes Q_j with closures inside the preimage, covering all but η of its volume, with the following property. If l_j is the side, there is an affine map A_j with linear part M_j, ||M_j−I||≤δ, and

    sup_{Q_j} |f−A_j| ≤ η l_j .

Indeed use the derivative at a center, all sufficiently small cubes about it and the Vitali covering theorem, then discard the tail. Boundary touching of closed cubes is harmless. In each such cube the same sup estimate with 2η holds for f_n for sufficiently large n. These choices involve finitely many fixed positive l_j before n varies.

Work in original lengths. In the source cube x_n+R_n Q_j inscribe a block-aligned cube D of side L a whole multiple of the primitive period with L/(R_n l_j)→1. The uniform discrepancy of F from the rescaled affine comparison A, including the appropriate translations, is at most 3η L on D. The volume of F(D) differs from det M_j L³ by O(η L³). To see this, the boundary images are within 3η L of the affine boundary and the affine parallelepiped trimmed by a sufficiently large constant times η L is contained in the image. The latter follows by the degree of the straight homotopy on the boundary, applied to every point in the trimmed region. The outer inclusion follows directly from the sup estimate. All these images are in the observation set y_n+R_n Ω for large n by the compact containment of the original cubes.

Take the torus with physical fundamental parallelepiped A(D) and periods obtained from the block lattice of D by M_j. Write h=√η. Use a cutoff on the source cube that equals one away from its hL boundary collar and zero in a thinner band at the boundary, with Lipschitz bound C/(hL). Replace F by A+χ(F−A), extended with these new periods. The displacement from A has Lipschitz seminorm at most 2δ+C√η by the product rule. It is periodic and zero near the cuts. Choose δ small compared with the fixed finite-cover threshold from Section 4 and then take η sufficiently small. The constant part of A is an allowed translation.

Keep the given partition G in the **physical** inner parallelepiped, trimming a width C₀ h L off the affine boundary. Take C₀ fixed and large relative to the uniform inverse Lipschitz constants. It is contained in F(D), and throughout this inner set and a two-unit buffer the periodic comparison images agree with the original ones. Indeed their preimages stay in the region where the cutoff is one, by the sup error and the affine inverse bound. All corresponding reference sites also lie inside D by the bounded reference diameters. Keep each of the old labels whose sites belong to D and merge all others there into the spare color. Use a half-open site convention so each torus label is represented exactly once. Outside the inner set fill with the marked periodic comparison partition. This gives the required local proximity on every unit ball, also across the cut. The construction only uses the old labels' volume caps on the inner part and requires no control of remote pieces. The sum of all positive volume excesses is at most the volume of the filling collar, O(h L³). The marked filler has area O(h L³+L²) there. This follows by counting the bounded reference cells meeting the preimage collar, using the uniform bi-Lipschitz bounds and sup estimate. The artificial cut adds at most O(L²) in the BV gluing inequality. Its width can be adjusted at a good slicing level without changing the estimates.

By (5) the true relative perimeter in F(D) is therefore at least

    σ det M_j L³ − C(h L³+L²) ≥ σ |F(D)| − C'(h L³+L²) .

The constants are independent of n,j and the choices of the finite family. Sum over the disjoint images. Their missed fraction in the observation set is O(η)+o_n(1). For example the preimages f_n⁻¹(Ω) differ from f⁻¹(Ω) by volume tending to zero, by uniform convergence on a common bounded set and the null boundary of Ω pulled back by f. The omitted preimage volume is then bounded by the Vitali tail and the blocks discarded at the cuts. Images have uniformly bounded volume distortion. Divide by the observation volume. First let n tend to infinity, eliminating the terms in L² because the family is fixed. Then let η tend to zero. This proves the asserted lower limiting density.

This comparison and the existence of a matching small deformation for the selected partitions are local theorems. A method providing such a comparison for **every** low-area partition, with a sharp penalty for the pieces where it fails, would have to supply a separate geometric argument.

