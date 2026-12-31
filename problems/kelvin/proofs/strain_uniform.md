# A nonlinear neighborhood independent of the number of periods

## The claim

The first eigenvalue on a long cover can go to zero. A Taylor estimate in the norm of the entire displacement will then lose its sign. We give a different argument. Both the volume error and the area remainder can be controlled by **local changes of displacement**. There is a price for using this observation on a network. One must select a parametrization of the moving walls which reproduces translations on each local neighborhood.

We state an abstract theorem in dimension three. Its application to the smooth Weaire–Phelan network is conditional on the hypotheses and results in directions.md and on the local regularity and second variation inputs below. We give the argument in detail because passing from a fixed period to uniformly many periods changes the quantifiers.

Let S be the wall network, counted once, in the lift of a periodic regular stationary partition with bounded chambers and a finite list of faces in its primitive quotient. Let a marking be F(x)=x+u(x) on S with u Lipschitz in the ambient distance. Take the images of the labelled chambers under a small Lipschitz perturbation of the identity extending this marking. For instance extend the components of u by the infimum formula, with a factor √3 on its Lipschitz constant. Periodic data have periodic extensions by this construction. Assume each new volume is exactly its old volume.

**Uniform stability theorem.** Under the assumptions below there are constants δ₀,c>0 depending only on the fixed primitive geometry such that for every finite-index period sublattice and every periodic u with Lip(u)≤δ₀,

    area(F S)−area(S) ≥ c ∫_S |D_τ U|²,                                (N)

where both sides are taken on that cover. Here x+U(x) is a particular matching of the very same deformed faces, constructed below. D_τ is the derivative along each film. Equality of the two areas forces the labelled images to be a common translation. There is no restriction on the absolute size of a translation, and the fundamental domain of the cover can be arbitrarily long in any direction. A small change per unit distance may accumulate into a large displacement.

For a compactly supported u of this size the total area change in the lift is strictly positive unless the images are unchanged. For a bounded, possibly nonperiodic u of this size the relative lower limiting area density in growing cubes or balls is at least the reference density. We give a quantitative version below. A zero-density perturbation can leave the density unchanged. The theorem does not cover arbitrary changes of incidence, unbounded affine drift changing the lattice, or a new network far from the original one. No numerical value of δ₀ is claimed.

## A. Assumptions and the spectral norm

1. Assume a locally finite periodic system of embedded disks, smooth in the interiors, meeting in threes with common edges and at the ordinary four-chamber tetrahedral tips. Use compatible cyclic orientations on edges, 120-degree conormal balance, and the regular tetrahedral tangent cone. The lifted wall network is connected. Each closed face has a bi-Lipschitz graph parametrization X_f over an orthogonal projection to a bounded planar Lipschitz Jordan domain with piecewise C¹ boundary. Take graph regularity C¹,α up to each closed face for some α>0, with the corresponding uniform first-order Taylor bound up to the corners. Take second derivatives in Lᵖ for some p>2. Each edge is a C¹,α regular arc up to its endpoints and has a fixed direction e with e·τ bounded below by a positive number along its arclength tangent. Interior angles in the projected graphs are strictly between zero and π at their corners. Only finitely many charts modulo periods are needed. In the Weaire–Phelan application these are the graph, chord and Sobolev inputs of [Jeong v2, Sections 2 and 5](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/05_goal_c_stratified_c1alpha.tex). The wedge coordinates used below can equivalently be taken as an explicit local chart hypothesis.
2. The singly counted area minus the pressure-weighted volumes is stationary. Its integrated second derivative for a periodic or compactly supported Lipschitz displacement U of this common skeleton is Q(φ) in the notation of continuum.md with φ=n·U. For that assertion assume the Jacobi formula with no extra tip distribution, as for the local second-variation inputs used in the smooth proof. The smooth ambient formula without a tip distribution suffices by the approximation below. Compare [Jeong's expansion, N5](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/05_goal_c_stratified_c1alpha.tex#L888-L963), for a more regular choice of matching. It is local and involves no estimate uniform in the size of the cover. Assume the shape operator lies in Lᵖ, p>2, with the Robin terms on the edges in Lᵠ, q>1. Use independent translations T a=n·a, orthogonality of their zero modes under Q₀, and zero linear coefficient of the phase form between translations.
3. Require positivity at every nonzero character on the volume kernel, positivity modulo translations at zero, and positivity of the resolved form of continuum.md at radius zero on its resolved kernel. The last condition is significant. Pointwise positivity on a punctured domain alone is not enough. In the application (5) and (6) of directions.md give it directly. The zero-radius volume equations force the rescaled translation transverse and the remaining field volume preserving. Minimizing the positive translation square leaves the even estimate (6) and the odd mass estimate on the translation complement. If the internal field is zero, the transverse square is strictly positive for a nonzero rescaled translation.

**Approximation in A.2.** We include the argument suggested in the separate nonlinear review. From every open-face point x take a column x+tN_f, where N_f is the fixed projection-plane normal and |t|≤η dist(x,S outside the open face) with 0<η<1/2. Extend the displacement constantly on these columns. Two points in columns from different faces are separated by at least (1−2η) times the distance of their base points. Within one face the orthogonal projection and the graph Lipschitz bound control that distance. The prescription is Lipschitz also against points of the remaining skeleton by the same separation estimate. Extend it componentwise to the ambient space, keeping periodicity or multiplying by a compact cutoff which is one on all columns with nonzero data in the compact case. In a neighborhood of each open-face base point the extension is the composition of the projection with a Lipschitz function on the plane. Therefore it is ambient differentiable at almost every such base point for area measure. Ambient mollification has uniformly bounded derivatives, converges uniformly, and has derivatives converging at these differentiability points by differentiating the kernel after subtracting the first Taylor polynomial. Tangential gradients converge in L² by dominated convergence. Normal speeds converge in H¹ since the normals have square-integrable derivatives. All area and volume coefficients pass to the limit, as does the Jacobi form by the integrability assumptions of A.2. This establishes the Lipschitz extension of the smooth second variation identity.

Here and in the sequel constants may depend on the primitive geometry. None may depend on the period sublattice. Choose for each primitive block a bounded list of neighboring lifted whole faces S_l containing the block representatives and every incident face needed for the local construction in B below. It is legitimate to enlarge this list a fixed number of times. We claim that for any compatible periodic φ,

    Q(φ)+P Σ_i |C_i φ|² ≥ c₁ Σ_l inf_a ||φ−T a||²_{H¹(S_l)}             (2)

with P finite and c₁ positive. The C_i are actual linearized chamber volumes. The same estimate applies to compactly supported φ by inserting into sufficiently large covers.

To prove it, write a nonzero frequency fiber in the periodic gauge as w+T a/r with w mass orthogonal to the three translations. Use the resolved form and equations F and D in continuum.md, which extend to r=0. On the compact set of parameters there is a uniform estimate

    F + P ||D||² ≥ c₂ ( ||w||²_H¹ + |a|² ).                             (3)

Indeed otherwise one could take penalty tending to infinity and tests of right-hand norm one with left-hand value tending to zero from above or smaller. Extract convergent parameters and a, and a weak H¹ limit of w on the fixed faces. The trace compatibility conditions are closed. The mass and the boundary and interior lower-order quadratic terms converge. This uses compact H¹ embedding in every finite Lᵇ on planar Lipschitz domains, compact trace into every finite Lᵇ on their curves and the exponents in A.2. Pairings of gradients with the strongly convergent lower-order fields converge weakly against strongly. The gradient term is lower semicontinuous. In particular F stays bounded below and D tends to zero. The limit has F≤0 on the kernel. The spectral hypotheses force w=a=0. Then all terms other than the principal gradient and the nonnegative penalty tend to zero. The gradients must also tend to zero, a contradiction. At the ordinary zero fiber use the same argument on the translation complement with the ordinary C₀, or simply restrict (3) to a=0 there. A pure ordinary translation costs zero on both sides of (2).

For a mode exp(i k·x)(w+T a/r), subtract on the block at lattice position l the constant translation with vector exp(i k·l)a/r. In coordinates relative to l the difference of the two phase factors is bounded by r times the fixed radius of S_l. Its gradient is bounded by r. Since n is H¹ on the closed faces, the local H¹ cost of the difference is controlled by the right hand norm in (3). At zero subtract the ordinary translation. For a sum of modes use the sum of these choices of translation. Sum over l by character orthogonality, in the same normalization as the energies. For real data take real parts of the chosen translations if needed. This proves (2). It avoids any inverse of a graph divergence with norm growing with the period.

## B. Choosing positions along edges

We construct a linear prescription for the *tangential* coordinate of a displacement on each edge. It depends on the normal speeds near its endpoints. The prescription has two different goals. Small displacement derivatives are needed to expand the area, while control by the normal speeds in H¹ is needed for the sign. Point evaluation alone cannot furnish that control in two dimensions.

### B.1 Local averages at all scales

At a tip v use radius s equal to arclength on the outgoing arcs. On each incident face one can use compatible conical coordinates (s,t), 0<s<4s₀, 0≤t≤1, with metric comparable to ds²+s²dt². Indeed in the projection take the convex interpolation of the two projected edge points at arclength s. In the flat variables (s(1−t),s t) its derivative approaches the invertible matrix of their two initial tangents, uniformly as s tends to zero. For sufficiently small s₀ it is bi-Lipschitz on a closed triangle, with its interior on the intended side of the boundary. Lift by the graph. Use the same s on both sides of every edge. Choose s₀ uniformly and neighborhoods disjoint.

Fix a nonnegative smooth function supported in (1/2,2) which is positive on an inner interval. For 0<ρ≤s₀, integrate over all incident sectors against K_ρ=χ(s/ρ)/ρ² and area. Define A_v(ρ) by

    (∫ K_ρ n⊗n) A_v(ρ) = ∫ K_ρ n φ.

The tangent normals at a tetrahedral cone span space. Positive sector weights and continuity at the tip give a uniformly bounded inverse. The map is linear in local φ and returns exactly a whenever φ=T a. Its values are bounded by C times the supremum of |φ|. On continuous data φ=n·V from a common displacement, A_v(ρ) tends to V(v) at the tip.

For an annulus of size ρ and any vector a the two estimates

    |A_v−a| ≤ C ρ⁻¹ ||φ−T a||₂,      |A_v'| ≤ C ρ⁻² ||φ−T a||₂         (4)

follow from exact reproduction, differentiating only the kernel and inverse. Both right sides use just ρ/2<s<2ρ. On a fixed enlarged annulus around a dyadic scale h, use instead one well chosen vector a_h. The following estimate holds for compatible speeds:

    ||φ−T a_h||₂ ≤ C (h ||D_τ φ||₂ + h^α ||φ||₂),
    |a_h| ≤ C h⁻¹ ||φ||₂.                                              (5)

In fact, on the six connected sectors subtract each sector mean. Scaled Poincaré and trace inequalities bound the bulk L² errors by C h ||D_τ φ||₂ and their outgoing L² trace errors by C √h ||D_τ φ||₂. Each defect in the four signed sums of sector means is then at most C ||D_τ φ||₂ by the exact trace condition. At a tetrahedral cone the subspace with zero sums has dimension three. Label the four cells and orient each pair. Zero cyclic sum on every triangle of the complete graph means its six entries are differences of four scalars. The three independent translations of the tangent cone span this space. Project the means onto it by fixed finite-dimensional linear algebra. Replacing the limiting normals by the actual normals adds at most C h^α ||φ||₂. This proves (5).

The radial field A_v(s) on a face therefore has H¹ norm bounded by C ||φ||_H¹ on the star. Indeed (4)–(5) bound the annular gradient cost by

    C [ ||D_τ φ||₂² + h^(2α−2) ||φ||₂² ] .

Take the annuli sufficiently enlarged to contain the kernel support throughout a dyadic band. They have bounded overlap. Hölder and H¹ embedding into Lᵇ for b>2/α show the weighted terms are summable, since 2α−4/b>0. The L² parts follow directly from (4). The puncture can be filled for the Sobolev statement by the zero H¹ capacity of a point, or by bounded truncations and logarithmic cutoffs. The same calculation with the scaled boundary trace gives on each edge of the star

    ∫₀^{s₀} |φ_f(s)−n_f(s)·A_v(s)|² ds/s ≤ C ||φ||²_H¹ .               (6)

For this, subtract the tangent-cone values for a_h on the band and use the boundary estimate for sector means in (5), the O(h^α) variation of n and (4) for A_v−a_h. Multiplication by 1/s cancels the factor h in the squared trace bound.

### B.2 Reproducing translations between the tips

On each edge E interpolate between the radial vector at each endpoint and a constant middle vector, using smooth cutoffs. Specifically take A_v(s) for s≤s₀/2, transition to the average of A_v(s₀) and A_{v'}(s₀) by s=s₀, and use the reflected prescription at v'. Call this vector W_E(φ). Use for the scalar edge motion along the fixed direction e

    B_E(φ)=e·W_E(φ).

It is essential to use an average reproducing translations in the middle. Setting the tangential component to zero in every middle segment would pin a long, nearly rigid motion to the laboratory frame. The construction with the radial recovery is inspired by [Jeong v2, N2–N4](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/05_goal_c_stratified_c1alpha.tex#L362-L793). Here we need reproduction on the *entire* edge, and the bounds after arbitrary local translation subtraction.

For given φ, the coupled vector on an edge is uniquely determined by B_E and the two incident scalar speeds on any two of its three faces. The rows are e and the two normals. The determinant has magnitude (√3/2)|e·τ|. The third equation holds by cyclic balance. On an open edge the traces have H¹ᐟ² norm bounded by the local H¹ norm of φ. To see this also for the matrix inverse, each normal is the trace of a W¹,ᵖ function in edge rectangles or corner charts, p>2. Pull back to the arclength coordinate and a common one-sided strip by Lipschitz extension and flattening, using the corner chart extended across the other edge. Smoothly cut off the matrix inverse away from the determinant bound. Products with these coefficients preserve H¹ in the strip by the two-dimensional Sobolev embedding and Hölder. The trace theorem and a bounded extension of H¹ᐟ² data give bounded multiplication on the edge. The radial part of W_E is already the trace of the H¹ radial field, and the fixed middle evaluations in (4) are bounded bulk averages.

For the full boundary of a face, the cross-edge part of the fractional norm at a corner must also be controlled. Subtract A_v(s) from the vector on both adjacent edges. By the inverse matrix and (6), each residual has squared integral against ds/s bounded by C ||φ||²_H¹. In the cross term the kernel is bounded by C/(s+t)², so integration in the other variable gives the required weight 1/s. The common radial field itself has bounded H¹ trace norm in the sense of the H¹ᐟ² boundary space. Nonadjacent closed segments away from corners are separated. Thus the edge vector data as a whole have the required H¹ᐟ² norm on each face perimeter. Every estimate applies after subtracting a fixed a from the displacement and T a from its normal data on the whole local neighborhood.


## C. Matching the actual deformed faces

### C.1 An extension with local support

Use on each projected face Ω the following fixed linear extension of continuous boundary data g. At an interior point y put d=dist(y,∂Ω) and average g over ∂Ω against a normalized kernel ψ(|y−p|/d) ds_p, with ψ smooth, nonnegative, one on [0,2] and zero on [3,∞). The normalization denominator is comparable to d by the boundary length bounds for a fixed Lipschitz Jordan domain. Denote the extension by H g. It preserves constants, is continuous up to the boundary, and has sup norm at most that of g. Almost everywhere the differentiated normalized kernel is bounded by C/d² with integral zero. This gives Lip(Hg)≤C Lip(g) by the support bound and the bounded path-to-chord ratio of the reference domain. The latter also follows from its finite boundary charts and compactness.

The H¹ norm is bounded by C||g||_{H¹ᐟ²}. For the gradient use

    |∇H g(y)|² ≤ C d⁻⁴ ∫∫ |g(p)−g(q)|² ds_p ds_q

over boundary points within 3d of y. In the layer h≤d≤2h the relevant y for a fixed pair occupy area at most C h² and require |p−q|≤12h. Sum h⁻² over admissible dyadic layers to get C/|p−q|². The L² estimate uses C/d times the single boundary integral of |g|², with a summable factor h. Near any corner v, a bound |g(p)−g(v)|≤K |p−v| passes to the interior with factor four because d≤|y−v|. All these estimates use fixed reference charts.

### C.2 A contraction in scalar positions

Fix a cover for now and let δ=Lip(u)>0. Parameterize each reference edge by arclength γ:[0,L]→S with the direction e selected as in A. Use a trial list b_E(s) of continuous real functions satisfying

    b_E(0)=e·u(γ(0)),      b_E(L)=e·u(γ(L)),     Lip(b_E)≤K δ ,

where K≥1 will be a fixed, sufficiently large constant. The list b_E=e·u∘γ is available. Use the sup metric on this closed set. For a bounded nonperiodic u use bounded lists on the lift, with the prescribed endpoints giving uniform bounds.

Given the trial, define a new edge position F(γ(s')) by the equation

    e·F(γ(s')) = e·γ(s)+b_E(s).

Both longitudinal functions are strictly increasing with lower slope bounded away from zero and have the same endpoint values. They give an orientation-preserving bi-Lipschitz matching. Subtract e·F(γ(s)) and use the endpoints to obtain

    |s'−s| ≤ C(K+1)δ min(s,L−s).

In particular the edge displacement U_b=F(γ(s'))−γ(s) differs from u(v) by at most C(K+1)δ s near the first tip, and likewise at the other end. Its Lipschitz seminorm is o(1) as δ→0 for each fixed K. Indeed differentiating the longitudinal identity almost everywhere bounds |ds'/ds−1| by C[(K+1)δ+ω(C(K+1)δ)], with ω a common modulus of the edge tangents. The derivative of the full displacement obeys the same bound up to a constant. The possible derivative of u along an arc is bounded by δ in arclength. Two trials give edge displacements within C||b−b' ||∞ by the lower slope bound.

Project a reference face and write X(y) for its graph and π for the projection to its plane. Match projected points by the map y↦P_b(y)=y+H(π U_b)(y). Also let R(y)=π F(X(y)), using the same origin for both plane maps. Both are identity plus functions of small Lipschitz seminorm, regardless of their constant shifts. They are bi-Lipschitz onto their images. The boundary images coincide by the edge prescription. Their interiors coincide by the Jordan curve theorem, or by extending the two small perturbations to bi-Lipschitz perturbations of the identity on the plane. Define the matching on this face by

    x=X(y)  ↦  F(X(R⁻¹(P_b(y)))) = x+U_b(x) .

The matchings agree as vectors on every edge. Put x'=X(R⁻¹(P_b(y))). The map from x to x' is uniformly Lipschitz. The previous local support estimate and the inverse Lipschitz constant give

    |x'−x| ≤ C(K+1)δ,         |x'−x| ≤ C(K+1)δ |x−v| near a tip v.       (7)

For instance P_b(y)−R(y) equals the boundary extension of π U_b minus π u(X(y)). Near a vertex subtract π u(v) from each. Away from it use any point on the same closed face and the fixed diameter and edge estimates. The integrated graph map uses no derivatives of the target beyond Lipschitz regularity. The displacement U_b has small Lipschitz seminorm also on the face. In projected variables R⁻¹P_b differs from the identity by a map of small seminorm, and the difference of the two evaluations of DX is small by (7) and its uniform continuity. Closed face path bounds transfer the derivative estimate to a Lipschitz estimate. Also ||U_b−u||∞≤C(K+1)δ on the entire network. The common trace and the uniform local path bounds at edges and tips imply a global small Lipschitz seminorm, using the last sup difference bound for points a fixed distance apart. Local path bounds hold on the conical charts by the transversality and the finite wedge structure.

Return the list B_E(φ_b) from B.2 with φ_b=n·U_b. This gives the trial map. At a tip, by the common limiting value of U_b, it gives the required endpoints. From (7) and the graph Taylor bound |n(x)·(x'−x)|≤C |x'−x|^(1+α),

    |φ_b(x)−n(x)·u(v)| ≤ C [ δ + ((K+1)δ)^(1+α) ] |x−v|                (8)

near that tip. Across the fixed star, with distance factor replaced by a constant, the same bound holds for subtraction of u at either endpoint. In particular the constant multiplying δ on the right can be chosen independently of K for (K+1)δ≤1. To see this, the u term is bounded by δ|x'−v| with |x'−v|≤C|x−v| independently of K, whereas all factors K from the relabelling occur in the higher power. Apply (4) to (8) and use the cutoffs on their fixed scales. The output Lipschitz seminorm is at most C₀δ+C₁((K+1)δ)^(1+α). Choose K>2C₀+1 and then take δ small. This gives a self-map.

For two trials the displaced reference preimages x',x'' of the same x differ by at most C||b−b' ||∞ by the sup bounds on the extension and inverse. Both lie within C(K+1)δ of x. Consequently

    |φ_b(x)−φ_{b'}(x)| ≤ C[δ+((K+1)δ)^α] ||b−b' ||∞ .

For the term n(x)·(x'−x''), subtract the linearization at x' and use Hölder continuity of n as well as |x'−x''|≤2C(K+1)δ. This bound holds also at the strata using the incident faces. Since B_E is bounded from sup to sup, the trial map is a contraction for small δ. Its unique fixed point gives the displacement U used in (N). All thresholds are independent of the size of the cover. At δ=0 use the constant translation directly.

### C.3 The derivative estimate

At the fixed point the vector values on the boundary of a face are precisely the linear solution in B.2 from φ=n·U. Therefore π U=H(π U|∂Ω) is controlled in H¹ by the nearby H¹ norm of φ. The normal-to-plane component of U is recovered from n·U=φ by a bounded linear combination with W¹,ᵖ coefficients, since the normal has projection on the plane normal bounded away from zero. For each constant vector a the entire argument applies to U−a and φ−T a on the local star, because the formula along every edge, the extension H and this algebraic recovery reproduce a constant vector exactly. In particular

    ∫_S |D_τ U|² ≤ C Σ_l inf_a ||φ−T a||²_{H¹(S_l)}.                   (9)

The finite neighborhoods S_l include the stars of all vertices on the faces at l. This is a bound for the actual fixed point. No invertibility of a linearized reparametrization on an increasing cover, nor any bound on vertex evaluation in two-dimensional H¹, has been invoked.

## D. The nonlinear volume errors are local

Use the pressure functional J=area−Σ_i p_i Vol_i with recurrent pressures p_i. The chosen marking agrees with the target on each face as a set, preserving the oriented labelled sides. This can also be checked by the two increasing edge maps, the projected Jordan interiors, and the near-identity planar maps after subtracting local translations. The boundary determines the enclosed chamber with its given orientation. Extension to an ambient Lipschitz isotopy is available since the chosen displacement has small seminorm.

Write ε=Lip(U), which tends to zero uniformly as δ tends to zero. On an oriented material chart the area vector under the straight deformation x↦x+tU is

    N₀+tN₁+t²N₂,    N₂=∂₁U × ∂₂U,

with N₁ linear in the two derivatives. The signed volume change of a chamber is the integral over its oriented boundary of U·(N₀+N₁/2+N₂/3) in these coordinates. This is the swept volume formula, by Stokes or Lipschitz approximation. One may replace U in this dot product separately in each chamber by U−a_i for any constant a_i. Indeed the integral of the oriented area vector is zero at each t for a closed surface, hence for each of its coefficients. In particular take a_i to be the value at any point of that chamber boundary. Then |U−a_i|≤Cε even on very large covers, by the fixed chamber diameters.

From the exact volume constraints it follows that

    Σ_i |C_i φ|² ≤ C ε² ∫_S |D_τ U|².                                (10)

For each i use Cauchy–Schwarz with its bounded boundary area on the two nonlinear terms. Count both incidences in the sum. For the pressure-weighted cubic contribution use |N₂|≤C |D_τ U|² and the same subtraction. For area, expansion of the norm of the material area vector costs at most C ε |D_τ U|² beyond order two. The first-order integrated functional vanishes by stationarity and its quadratic coefficient is Q(φ)/2 by A.2. Thus, for equal final volumes,

    area(F S)−area(S) ≥ Q(φ)/2 − C ε ∫_S |D_τ U|² .

Combine (2), (9), (10) and decrease δ₀ once. The remaining positive constant is independent of every period, as asserted in (N). If the integrated squared derivative vanishes, U is constant on each face and hence on their connected union. This gives a single translation. Conversely the fixed point for a translated network gives that constant and the area cost is zero.

## E. Compact and aperiodic competitors

For a compact perturbation copy the marking on a sufficiently large cover with a collar of unchanged blocks. The common Lipschitz constant of the copies can be kept within the chosen bound by taking the spacing sufficiently large. Chamber volumes in the collar are unchanged. Area changes in one period are exactly the original finite change. A single global translation respecting the labelled unchanged chambers is the identity. This proves the compact assertion.

Now let u be bounded on the lift, with no periodicity. The fixed-point construction on bounded lists applies unchanged and U is bounded. Cut off U outside a cube of side R using a collar of fixed width. Take the cutoff equal to one on a slightly enlarged cube, large enough to contain every S_l for the blocks fully inside the observation cube. Denote the truncated field by V. It need not generate a small deformation in the collar. Use stationarity, the second derivative identity at zero and (2) **only as linear and quadratic statements** on V. They hold for arbitrary Lipschitz V by scaling. Inside the cutoff plateau (9) applies locally since the matching there is unchanged. On the transition shell the field, derivatives and integrals per cell are bounded by constants depending on the sup displacement and the fixed charts. There are O(R²) cells intersecting a fixed-width shell by periodicity and bounded diameters. The volume equations in the plateau supply (10). Outside that plateau any additional squared linear fluxes cost O_U(R²).

More explicitly, add the linear and quadratic terms for whole faces and whole labelled chamber volumes with anchors inside the observation cube. Replacing the field by V and summing these terms over the full lift changes that sum only by O_U(R²). The linear sum is now zero and the quadratic sum equals Q(n·V)/2. The argument giving (9) bounds the interior derivative cost by the local terms of (2). The remaining Taylor errors of the original complete faces and chamber volumes are bounded as in D. All neighboring lists extending across the chosen boundary have bounded extra costs on the shell. This gives the lower bound

    area change ≥ c ∫_{S inside the cube} |D_τ U|² − O_U(R²).

Bounded displacement makes an anchor count and relative perimeter in the actual observation cube differ by only O_U(R²), including any walls coincident with its boundary. Dividing by R³ proves the lower density assertion. Balls have the same shell estimate. This argument does not replace bounded displacement by an arbitrary unbounded rotation or shear on the lift.

## Limits

The proof uses a marked deformation of the entire skeleton, small Lipschitz seminorm and the conditional second variation input. It does not compare a sequence of topology-changing defects to the smooth foam simply because its volume-averaged distance tends to zero. Nor does it pass from an arbitrary small L¹ difference to a marked deformation with constants independent of the period. The geometric problem of producing such control, or an alternative lower bound for networks with new neighbors, remains separate.

