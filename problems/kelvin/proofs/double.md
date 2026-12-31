# A conditional comparison for the smooth foam on a doubled cube

## Precise implication

Let the smooth reference be the periodic equal-volume Plateau cluster described in [M. Jeong, Existence and quantitative local minimality of the Weaire–Phelan foam on a fixed cubic torus, v2](https://hexagonmath.org/2612.02396v2). We use **specific external analytic and geometry inputs**, listed below. Conditional on these inputs, on the cube of side four with 64 separately constrained chambers, the Jacobi form on compatible H¹ normal fields dominates **0.08 times surface L² mass** on the orthogonal complement of translations in the volume kernel. The same holds for any period group between the primitive and doubled lattices. This statement concerns second variation. It does not assert nonlinear minimality among nearby partitions of changed topology, or stability on arbitrary periods.

Jeong's v2 comparison concerns the cube of side two. We use the regularity, material estimates and local enclosure data at that scale. We do not assume its spectral conclusion, integer factors, uniqueness or nonlinear minimality. Our sector decomposition, treatment of the singular edges, pressure penalty, condensation and arithmetic verification are separate. In particular, applying the original conservative lower form at the new phases in a floating experiment produced negative test values at X. This is a limitation of that lower estimate. The principal change below is to keep the cancellation of the three Robin coefficients even in the singular part of the tip.

## Inputs and notation

The external numbers are read from the unmodified [published certificate](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/research_v2/goal_b/goal_b_coercivity_cert.json). The verifier checks the file digest. The following are hypotheses about the true equilibrium and welded center, not consequences of matching a file digest.

1. Use the geometry, labels, patch orientations and symmetry action of paper 3 v2, §§2–3 and Appendix B. There are 120 quadrilateral patches with matching affine parameters along identifications, and the abstract incidences in the lifted A15 tiling. The three prototype Coons squares have 48,48,24 copies. The first two are curved half-pentagons, the last a flat quarter-hexagon. On a junction the three cyclically oriented normal speeds sum to zero on the common trace. On artificial joins they agree in common orientation. Use the authors' Jacobi formula with positive signed edge term, inward pressure convention as fixed by their formula, and the three independent translation Jacobi fields. In particular these fields are in the volume kernel. Translation by a period, coordinate reflections and cubic permutations with their specified shifts act isometrically.
2. As in §3, denote the true form by Q*, the comparison form by Q₀, their mass by M*,M₀ and gradient energies by E*,E₀. Assume the material pullback, relative area error j, and bounds |Q*−Q₀|≤e_g E₀+e_m M₀ and Q₀≥α E₀−C M₀ with the values of j,eps_grad,eps_mass,alpha,C in the bridge record. These estimates use face and edge inequalities summed with bounded incidence. They are assumed with the same constants on the lift, as is justified by the local derivation in v2. We need only the relative area error for fluxes. In particular M*≤(1+j)M₀. For the gradient-reserve extensions assume E*≤(1+g_d)E₀, with g_d the G_relative upper bound of the same record, as in [Jeong’s metric estimates, lines 245–255](https://github.com/rathmango/project-kelvin/blob/6cf9bf96f940d0af0a2868072ed8fb23b8de515f/paper3_v2/sections/03_goal_b_coercivity.tex#L245-L255).
3. On each of the 2,400 prototype parameter triangles K let J₋,J₊ bracket the comparison area density J. Let G=Jg⁻¹ for the metric g of the chart, so det G=1, and use G≥ℓ LLᵀ. Assume the rational enclosures in the cells record for these quantities and the lower tip distances. Use the 128 regular Robin and speed enclosures including the signs, the corner lists, zero Robin for seam 8, and the stated regular versus terminal interval designations. We check the original local-matrix digest from these coefficients and the old local budget table as a calibration control. This neither re-establishes their geometric containment nor uses their final spectral bound.
4. Assume the v2 projected tip geometry and bulk bound |A|≤0.23 min(0.14,s)^(−0.36) for nearest projected tip distance s on curved charts. Use the radial disk inequality there for the **bulk term alone**, with disjoint outer disks of radius b=0.085 and reported inner radii a covering the designated corner cells. For every terminal interval on a common edge, arclength l from its endpoint is short enough that the other endpoint is farther away. On any incident curved sheet its projected distance used in the curvature estimate is at least 0.97 l, by the same chord and slope bounds. Equivalently use the resulting bound |q_i|≤0.27 l^(−0.36) for the welded Robin coefficients, together with their cyclic identity Σ q_i=0. This last identity follows directly from defining q by cyclic differences of the three normal curvatures. All three traces use the same welded arclength. At a mirror the two equal q values and their negative double have this property as well.

Local form comparisons extend to complex speeds by adding the real and imaginary estimates. On a doubled cube phases are signs, so real calculations suffice. A full resynthesis of the analytic inputs from the v2 equilibrium construction has not been performed here.

## 1. Interpolation and interior budget

Let v on K be the Crouzeix–Raviart affine interpolant of u by the three parameter-side means, and e=u−v. The zero side integrals of e give ∫∇e=0. Put

    D_K = ℓ ∫_K |Lᵀ∇e|²,     h = diam(L⁻¹K),     B = h²/(2 |K| ℓ).

Use the triangle estimate ||e||₂≤c h ||∇e||₂ on the transformed triangle with c=0.1893 for zero means on all three sides [Xie, Xie and Liu, Lemma 1 and Eq. (17)](https://mathweb.sc.niigata-u.ac.jp/~xfliu/pdf/2017_XieMantingXieHehu_LIU.pdf). Transforming back gives

    J₊ ∫_K |e|² ≤ c_K D_K,       c_K=J₊ c² h²/ℓ,
    avg_side |e|² ≤ 2c(1+c) B D_K.

For the second inequality integrate div((x−x_opposite)|e|²) on the transformed triangle. Only the chosen side contributes and its altitude times length is twice the area. Cauchy–Schwarz and the first inequality finish the estimate. Affine transformations preserve side averages.

The v2 radial estimate without its edge summands has coefficients

    η = 1.25 z³ (0.23)² (1+1/δ) L_p,
    V_c = 1.25 z (0.23)² 2(1+δ) I_p /(b²−a²),
    I_p = a^p/p,    L_p=I_p[log(b/a)+1/p−1/2+a²log(b/a)/(b²−a²)],

where p=1.28, δ=0.35, z≤1.016. This follows by integrating the radial Cauchy–Schwarz estimate from s<a to radius R in the annulus with weight 2R/(b²−a²), before converting the metric. The integrals are increasing in a. For L_p one can differentiate the product: the derivative from log(b/a)+1/p−1/2 alone and the power gives a^(p−1)(log(b/a)−1/2), positive in this range. The added term has positive derivative since 2 log(b/a)>1. The program bounds them at a=0.00651 with log(b/a)<2.6. Thus η<0.001 and V_c<0.032. Deduct 0.001 from the gradient factor on all active curved cells, and add 0.032 to the mass potential there outside the designated corner cells. Include the regular squared curvature bound on noncorner cells using each lower distance. There is no bulk potential on the flat chart. Call the resulting gradient factor w and mass potential V. The code uses the zero lower distances for the designated corners. The v2 disk argument intentionally overcharges cells partly in a disk.

## 2. A singular trace comparison

Here is the estimate that replaces the edge part of the disk inequality. For any side from a corner parameterized linearly by r∈[0,1], with r=0 at the corner, put p=9/25. Then

    ∫₀¹ r^(−p) |e(r)|² dr ≤ (5/2) B D_K.                              (1)

To prove it, write x=ρ[(1−t)a+t b] on the triangle translated to the tip, with a,b the other two vertices and t=0 the side in question. The Jacobian is 2|K|ρ. Both |L⁻¹((1−t)a+t b)| and |L⁻¹(b−a)| are bounded by h. Hence

    ∫ ρ |e_ρ|² dρ dt ≤ B D_K,     ∫ |e_t|²/ρ dρ dt ≤ B D_K.

Let d=1/32 and g(ρ)=(ρ^(−p)−d^(−p))₊. Its integral is m=p d^(1−p)/(1−p), and its weighted mean of log(1/ρ) is log(1/d)+1+1/(1−p). By integrating from the opposite side ρ=1, using the side estimate with γ=0.451>2c(1+c), radial Cauchy–Schwarz and the triangle inequality in L²(g dρ dt),

    ∫ g |e|² dρ dt ≤ I B D_K,
    I=m(√γ+√[log 32+1+1/(1−p)])².

Integrate the derivative of (1−t)|e|² in t to pass to t=0. The additional cost is at most 2√(I R) B D_K by Cauchy–Schwarz, where R=max ρg(ρ)=p d^(1−p)(1−p)^((1−p)/p). The constant part of the weight costs d^(−p) γ B D_K on that side by the ordinary trace estimate. The integer comparisons in tip.py verify d^(−p)γ+I+2√(I R)<5/2. These estimates for smooth functions extend to H¹ by density (subtract the affine interpolant before taking the limit) and Fatou. No tip value of u is used.

At a triple, let |q_i|≤H and Σq_i=0. On u₁+u₂+u₃=0 one has

    Σ q_i |u_i|² ≥ −H/√3 Σ |u_i|².                                    (2)

Indeed the coefficient polygon has vertices the permutations of (H,−H,0). For one such vertex write u₁=(s+d)/2, u₂=(s−d)/2, u₃=−s. The difference of the first two squares is Re(s conjugate(d)), bounded by (3|s|²+|d|²)/(2√3). This proves (2) by convexity. The same coefficient bound H=0.27 l^(−p) is available simultaneously, including the flat receiver.

On a terminal parameter segment with velocity vector b in the parameter plane put A=ℓ LLᵀ. Since det G=1, adj G=G⁻¹, and adjugation on two-by-two symmetric matrices is a congruence by a quarter turn. Hence the squared physical speed lies between J₋ det(A) bᵀA⁻¹b and J₊ bᵀA⁻¹b. Use outward roots s₋,s₊. Arclength is at least r s₋. Thus after summing the triple we can charge each negative term by

    R ∫₀¹ r^(−p)|u|² dr,    R = 0.157 s₊ s₋^(−p).

The factor exceeds 0.27/√3. On the affine trace with midpoint value v_i the endpoints are v_i±(v_j−v_k). Integrating the linear square gives, independent of the endpoint order,

    ∫₀¹ r^(−p)|v|² dr ≤ [1.1 |v_i|² + 0.9 |v_j−v_k|²]/(1−p).

For the normalized weight the first two moments of 1−2r are μ=1−2(1−p)/(2−p) and ν=1−4(1−p)/(2−p)+4(1−p)/(3−p). Young's inequality works since ν+10μ²<0.9.

## 3. The lower pencil and volume allowance

For each regular side take the signed lower Robin bound times interval length and the lower speed for positive sign, upper speed for negative. Split it into positive and negative parts. Charge the negative part times |v_i|²+|v_j−v_k|²/3 and credit the positive part times |v_i|² by Jensen on the actual trace. For each terminal side instead use the preceding bound R times the weighted estimate on v. Let U be the sum of the negative affine side costs and W the positive credits. Let t be the sum of the **error** multipliers for negative terms, i.e. 2c(1+c)B times each regular negative coefficient or (5/2)BR for a terminal term.

Use m_K=J₊|K| Σ |v_i|²/3, the CR diagonal mass. Split v+e by Young with

    e_v=max(1/100,5 V c_K/w),   e_r=max(1/22,3t/w),
    a_K=w−(1+1/e_v)V c_K−(1+1/e_r)t.

The lower stiffness is the sum of wℓ ∫|Lᵀ∇v|²−(1+e_v)V m_K−(1+e_r)U+W. With K_h this sum, M_h the summed mass, and ℛ=Σ a_K D_K, we have

    Q₀ ≥ K_h + ℛ,      √M₀ ≤ √M_h + √(k ℛ),       k=max c_K/a_K<0.0003.

The rational computation checks every a_K and k. For the chamber constraints use the unnormalized incidence flux vector C_h v with area densities J_m=(J₋+J₊)/2 on each triangle, and d_J=(J₊−J₋)/2. Define Γ,D as twice the maximum over chambers of the respective sums of |K| J_m²/J₋ and |K| d_J²/J₋ on their incident triangles. Each physical triangle enters two chamber sums. Subtract the exact flux which is zero on each chamber. Apply Cauchy–Schwarz in the triangle list of each chamber, then sum over chambers. The terms are J_m(v−u), (J_m−J)u, (J−J*)u. Using |J−J*|≤jJ yields

    ||C_h v|| ≤ √(Γ k ℛ) + [(1+j)√D + j√Γ] √M₀.

These estimates hold for every character by unit moduli. We obtain Γ<11 and D<0.009. With pressure penalty P=2 and λ=1/8 set

    f=2P k Γ, d=2P [(1+j)√D+j√Γ]², m=λ/(1+λk/(1−f))−d,
    μ=[(1−e_g/α)m−e_m−e_g C/α]/(1+j).

Whenever K_h+P||C_h v||²≥λ M_h holds on the interpolants in a subspace, Q₀+dM₀≥λM_h+(1−f)ℛ there. Weighted Cauchy–Schwarz gives Q₀≥m M₀. The material bridge gives Q*≥μ M*, and the program checks μ>0.08 even with the relaxed constants. Imposing b linear conditions on the interpolants costs at most b conditions on the original fields.

## 4. From 145,120 variables to signed integer pencils

Use one oriented field per physical face, from the smaller chamber label to the larger. An interior trace on an artificial seam agrees with its other occurrence. On a triple in sorted pair order ab,ac,bc the traces satisfy x_ab−x_ac+x_bc=0. There are 1,160 internal edge means per patch, and 20 per seam with one slot on 72 artificial seams and two independent slots on 112 physical junction segments. Thus the space has

    120 · 1160 + 20 · (72+2·112) = 145120

degrees of freedom per character. Volume testing adds eight auxiliary real pressure variables. The augmented matrix has blocks K_h−λM_h, C_hᵀ, C_h, −I/P. Completing the square in pressure gives precisely the penalized form plus eight negative squares.

**Orientation and lifts.** The labels of the four corners of each model patch are integer hundredths used as combinatorial identifiers modulo 200. Regenerate all patches by signed coordinate permutations with a shift of (100,100,100) on odd permutations and check every ordered incidence against the data. The three model lifts are those appearing explicitly in Jeong's Appendix B, with (62,29,39,63) standing for the four positive interior label parameters. Around (62,0,29) use cells (0,0,0) and (50,0,100). Around (50,50,50) use (50,0,100) and (0,100,50). Around (0,0,100) use (50,0,100) and (−50,0,100). The abstract negative lift of the last cell is important. Reflection, permutation and global translation preserve the rule of taking the identified representatives nearest in each coordinate to the first corner. All required differences have absolute value strictly less than 100 and the verifier checks agreement of both endpoints and both chamber lifts from each side anchor.

For q in {0,1}³ the sign for a primitive shift s is (−1)^(q·s). With a patch anchored at its first corner, lift the starting point of the canonical directed side in this patch and use that sign on its 20 means, reversing their order if needed. The difference of the two pressure variables uses the separate signs of the two chamber lifts. The 81st local variable is just this signed difference. The other 80 are the four lists of boundary means.

**Condensation.** In each of three 1,241-variable local matrices, eliminate all 1,160 interior variables. Start with the exact upper triangle of the rational form multiplied by 2^45 and rounded down to integers. Subtract 1,241 on its diagonal to dominate rounding error by the maximum absolute row sum. Check positive protected pivots on the interior. This gives a lower form on the remaining 81 variables. Insert it for every patch of its type. These lower forms are invariant under the coordinate reflections because the image patch uses the same ordered parameters, and all its entries acquire one common sign including orientation and the translated anchor. The primitive cube and character signs make the transformation an action of the three commuting involutions. The inertia calculation can thus use all eight real joint eigenspaces. We apply the decomposition **after** elimination. A local inequality already holds in the original variables before restricting to any symmetry.

**Projection.** On a side orbit start with one trace coordinate basis, or (1,1,0) and (0,1,1) for the three ordered traces. Project each by summing its images over the eight sign flips with weights (−1)^(χ·g) for the desired reflection character χ. Include the translation sign from moving the side anchor, and negate when the order of chamber labels reverses. These projected vectors span the orbit eigenspace, since basis vectors on other sides in that orbit are translates of their span. Restriction to the representative is injective in this space. Drop zero and dependent vectors, divide by the common integer factor, and repeat for each of the 20 segments. All directed side parameters are preserved by the actions. For pressure orbits the procedure is the same with the one scalar slot. Their squared lengths give the diagonal weights of the negative block. The program assembles the resulting congruences as sums of exact integer products. The dimensions sum to 5,920 boundary degrees and eight pressures for each q. The block counts marked “rank” in the output count *auxiliary pressure coordinates*, including the constant pressure at zero frequency.

**Protected pivots.** In pivots.cpp an arbitrary nonzero integer diagonal p is eliminated by congruence. Let x be the off-diagonal column with d active neighbors. On those neighbors subtract an integer approximation to xxᵀ/p with error strictly below one per entry and also d times the identity. Thus the residual is below the true Schur complement in quadratic-form order. This works with either sign of p. Every integer quotient q is checked by |x_i x_j−p q|<|p| using signed 128-bit arithmetic. A hardware floating quotient only proposes q. The fallback uses integer division. The code checks a 2^60 magnitude cutoff and the products fit in 128 bits. Require assertions and ordinary IEEE arithmetic, without unsafe math flags. Repetition bounds the nonpositive index of the original matrix above by the number of negative pivots, since each dropped positive square contributes zero and each negative square one. In the local elimination all interior pivots must be positive and the same reasoning leaves a lower boundary matrix.

**Conclusion.** The possible sign characters, modulo the cubic symmetries, are 000,100,110,111. The eight reflection blocks give at most 11 negative pivots in total at 000 and at most eight at each other representative. Subtracting the eight auxiliary negatives gives nonpositive index at most three at 000 and zero elsewhere for the shifted, penalized form. By the comparison this leaves at most three dimensions below 0.08 in the true constrained Jacobi form. The three translations are independent, have zero form, and pair to zero with every test. If another vector orthogonal to translations had Rayleigh quotient below 0.08, their span would give a four-dimensional contradiction. This proves the stated implication including on the full doubled torus by finite Fourier decomposition.

Run python3 -B proofs/double.py with a C++17 compiler supporting signed __int128. Neither numerical scouting nor Jeong's saved LDL factors are used. This is a conditional mathematical proof with a finite arithmetic component, not a full formalization. The three signs do not test all characters of longer periods.
