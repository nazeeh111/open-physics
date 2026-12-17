# Conditional curl estimate and a second averaging

I verified Stack+ 05f39a43c1ec51c0335a839ad6883c8679eff7ea0a9bcd89eb9868194d416c18 at work/thermal16, with plaquette-screening.md SHA-256 30aa54ff4ce064fa211a54f2e6a85144566ef3b9ec8c6753d6afa5ec27bc9b88. Steps 2–4 pass under the prescribed rectangle moment bounds from step 1. The calculation below strengthens the exponent by using the two arguments of the covariance and the same cutoff twice.

## Checks on the first version

The tree from the marked vertex uses a given positive link l=xz on the path to x only if l occurs in reverse and is the final step. Indeed a coordinate after this axis would have nonzero displacement at x and contradict traversal of that particular link with its final transverse coordinates. In this case T_x=T_z U_l^{-1}. Thus the generator Ad(T_x^{-1})a acting on the left is the right derivative with coefficient Ad(T_z^{-1})a independent of the link. In either case it is divergence free. The conditioned exterior is unchanged. In the fundamental trace metric the derivative of −Re Tr on the left is the real inner product with the skew generator, with reverse orientation contributing a minus sign. Rebasing the derivative on the appropriate endpoint before rotating by the frozen path gives the stated projected Lie component. There is no derivative of the moving frame in this evaluation of the action.

An exact cube identity avoids any choice of incompatible rebasing paths. Let V_abc be the three-step transport along the permutation abc from the lower corner to its opposite. Use the sequence of paths 123, 213, 231, 321, 312, 132, 123. The ordered product of each V times the inverse of the following V is the identity by cancellation. Each transition interchanges adjacent steps and supplies one of the six cube plaquettes with the signed boundary orientation, up to a common orientation change, conjugated by a prefix of length zero or one. Thus the stated rebasing and linearization errors follow from Hölder, with no transport along long paths in this Bianchi calculation.

With the lattice Laplacian positive, ΔG_R=δ−φ_R and summation against dK and d*K costs the ℓ¹ norm of the first differences of G_R. The cutoff removes all boundary terms on the box. In the sum of transformed face products, opposite directed interior link terms cancel on linearization, since U^{-1}−I=−(U−I)+O(|U−I|²). For a boundary product of O(R) links the difference from its first-order sum is bounded by Σ_{i<j} |U_i−I| |U_j−I| by unitarity and telescoping. The L⁴ cost, and likewise the L⁸ cost using the sixteenth chord moments, is O(R³/β) before scaling. Two differences of φ_R in the two face directions cost C R^−6. The number of terms is O(R⁴), giving the required O(R^(−3/2)+R/√β) bound for the weighted sum. The use of L⁸ here supplies L⁴ for a conditional square.

## Stronger diagonal estimate

Keep this one tree rooted at p and the same exterior and Y conditioning throughout. Put K(x,f)=E[〈B_x^A,B_f^A〉] for arbitrary oriented x in the support of the weighted face sum, and let W(x,f)=K(x,f)−d_A P_{x f} for the infinite projection in one color. Both kernels are symmetric. With x fixed, use the preceding argument on the f coordinate. In differentiating 〈a,B_x〉 for an interior link the terms in the word U_x give the signed incident coefficient times √β, with the same scaled error as for p. The extra variation of the based frame T_base(x) gives the infinitesimal conjugation [J,B_x], because the Lie projection is equivariant and the summand is an ideal. Its coefficient J has bounded norm independently of R since an ordered coordinate path uses each link at most once and all remaining factors act isometrically. This remains true if the same link also occurs on the face. The frame term after division by √β thus costs O(β^−1/2) in L⁴, absorbed. The Bianchi estimate simply pairs with any B_x having the same moment bound. There is no increase in the number of factors beyond the stated sixteenth chord moments.

Using the same Green function centered at p for every x gives the L⁴ estimate, uniformly in x,
    W(x,p)=Σ_y φ_R(y) W(x,p+y)+O(R^(3/2)/√β).
Apply it at x=p, use symmetry, and apply it at x=p+y. Since Σ|φ_R|=O(1), this yields
    W(p,p)=Σ_{x,y} φ_R(x)φ_R(y) W(p+x,p+y)+O(R^(3/2)/√β).
The K part of the double sum is exactly E|Σ_x φ_R(x) B_{p+x}^A|². By the L⁸ weighted rectangle bound its L⁴ norm is O(R^−3+R²/β). The P part is a quadratic form of a projection and is bounded by d_A ‖φ_R‖₂²=O(R^−4). Thus
    ‖E|B_p^A|²−d_A/2‖₄ ≤ C (R^(3/2)/√β+R^−3+R²/β).
Taking R=floor(β^(1/9)) gives O(β^−1/3). This uses a smaller box, still satisfying step 1 and the disjoint halo condition in step 5. Subject to the response expansion of step 5 this gives O(N s³ β^(−8/3)) for the absolute response and a lower cut o(h β^(2/3)) under the indicated tuning. It makes no claim about the intermediate precision integral or about a physical gap.


## Second integration and contraction of colour brackets

I verified Stack+ 73ecebde7d49d0c37bb1a56ca2517a51d1fcf8d5b66c54623382f775ecc30e98 for work/thermal16/screening-second.md SHA-256 abb7db8131af516d9d3ff87b6beb0b994c3a9c60b1ed8aff555593d864e5e5e3. This strengthening passes, including the stated β^(−1/2) estimate. When using F_e for all components in the cochain equality, define it first with a full Lie algebra basis and then project the paired identity onto the chosen ideal. Equivalently project every cochain term onto that same ideal. Distinguish the random link or face Lie variable in a commutator from the observed record Y.

For a positive tree step the moving generator acts by a on the left of the prefix after the edge. For a negative step, T_x=T_z U_e^−1 gives T_z D_ea(U_e^−1)=−a T_x, yielding the opposite sign. All occurrences are unique in the ordered paths. Thus the coefficient of a after differentiating a transformed link is a sum of the two endpoint traversal signs with the signed incidence at that link. Its remaining terms are O(δ). The leading contribution in D_ea B_f from the frame is the exact bracket and the incident contribution has signed coefficient √β. Both the left and reverse orientations are accounted for.

Projection of the product of two skew Lie elements equals half their bracket because the anticommutator is symmetric and the bracket is in the Lie algebra. The force rebasing uses only finitely many short connectors. In the six-face expansion one can use the adjacent-interchange path identity above. Replacing a connector by its Lie projection costs O(δ²) after pairing against a scaled face. Errors in the pair products of faces after scaling cost O(δ/√β+1/β) and the cubic remainder of the transported faces costs O(1/β). L³² bounds suffice for all these L⁸ errors. The colour-class entropy remainder with w^16 still lies below the target moments for s≤β^−40.

The weighted force identity uses the same fixed exterior before either integration. At each link the integration by parts pairs a generator with the same basis vector. For the test H the frame term therefore vanishes exactly by invariance of the metric. The incidence contribution is O(R^(−3)) using the ℓ¹ bound on d*G_R and the sup norm of φ_R. For the test [Y,B_f] the two leading terms in its derivative vanish separately after contraction against a. The remaining nonincident contribution costs O(Rδ/√β), including the double bracket from a varying frame. The four incident links cost O(δ²) after normalization and the sup norm bound on the Green weights. In particular this uses neither independence of the Lie variables nor cancellation between different faces. The external score terms are negligible by the stated Gaussian moment bound.

At R=floor(β^(1/6)), H and the cochain error both have L⁸ norm O(β^(−1/4)). Pairing their sum with the bracket test gives O(β^(−1/4)δ). The total after all weights involves R β^(−1/4)δ=O(β^(−1/2)), R²δ/√β=O(β^(−7/12)) and Rδ²=O(β^(−2/3)). Finally the weighted incidence of the central face is (dd* G_R)_{pp}=1/2. Only the two scalar Laplacian components parallel to the face contribute, each giving one quarter by coordinate symmetry and the uncut Green function near zero. On the central paths the link errors are O(β^(−1/2)) since the paths have bounded lengths. These bounds justify the sharper proposed conditional second moment, with the signed thermal response still requiring the other parts of the argument.


## Assembled proof, Sections 2–4

Stack+ 08ebdb45e8c4e54738f377f6888d754c81c3d11ac928b5078eb37bf428554d34 at work/thermal16 passed the integrity check. Its current-input check reports that plaquette-screening.tex changed. I reviewed the assembled live text with SHA-256 34b0420ac251bf8031cd1e1a57269f790e9bafebcb84faddcd55d21ab9b9a6aa. The author reported a spacing change. My check applies to the stated live digest. The conditional second-moment argument passes under the rectangular exponential estimate, with the conditioning, powers and order of integration as stated. This return does not address the later operator or pressure applications.

Each colored class needs at most the rectangular periods available. On w≤2, the spare exponential absorbs (w/u)^16 after extracting w^16/u. The entropy contribution after summation is O(R⁴u√s), absorbed by u^16 since R⁴√s≤β^(2/3−20)≤u^15. Averaged tilt is translation invariant on the cover including through the seam. This gives the thirty-second chord moment, sufficient for every product of up to three uncontrolled normalized factors in the eighth norm. The path derivative along a reversed tree edge is a right derivative independent of that link. Differentiation of the reverse segment therefore gives minus a in the tree frame. The incidence and bracket signs agree. In the six cube quotients the bottom ij, upper ik and bottom jk faces are positive, all opposite faces negative. This is minus the usual oriented coboundary for the indicated orders. The commutator expansion is unaffected by the common sign. The force sign follows by cyclic rebasing at the source and reversing the face when the edge occurs negatively.

In the weighted rectangle sum there are O(R⁴) terms and the mixed second difference is O(R⁻⁶). The partial rectangle bound thus gives the stated R^(−3/2) and R/√β terms. On the interior differentiated edge the field term costs at most O(R√(s/β)) times the eighth norm, by conditional Jensen followed by ordinary Hölder without independence. For U′=[Z,B_f], both c_e[a,B_f] and √β ε_ef[Z,a] are orthogonal to a before averaging, even when the tree derivative and direct edge derivative both occur. Only the incident term proportional to √β δ² needs the uniform norm of A(e) at four links. The other errors use its sum norm. At R=floor(β^(1/6)), multiplying by the coefficient sum gives respectively the exponents −1/2, −7/12 and −2/3. The remainders and external term are smaller. The Green diagonal uses two of the four equal Laplacian components and retains the correct coefficient dim(𝒜)/2. A displaced central plaquette may use a tree recentered at its base without changing its ideal norm, because the group is connected and adjoint transport preserves each ideal.

## Second Stein integration and the angular derivatives

I verified Stack+ 8bdc622f827e69515153736e26484d296cf6d1e501cbb825ffba212a809a72ae at work/thermal16 against the current screening-operator.md, SHA-256 26db8ded9f75ad0c34baf1418d30818e5e42b28fbccd62eb59cc35e5ee295dc2. The first three steps pass. I cross-checked the local derivative and bracket formulas against the evolving text of plaquette-screening.tex, SHA-256 a482f77337bdd265a289f83886a25fc4df42b26efde740dfb7752a6d944a1560. The argument uses only the zero-tilt conditional measure and fixed patch size.

The power-envelope multiplication is valid without independence. Apply weighted Young to the product for each pair of templates, then sum positive deterministic coefficients. Terms left after extracting the first-order brackets use at most three uncontrolled factors, with any higher group differences bounded by compactness before counting degrees. The unscaled transformed link in a bracket near f has degree-one size d_f=√(ρ_f/β). An unscaled projected face chord at that location has size β⁻¹ᐟ²≤d_f. A second cochain identity centered at f can keep the original frames. All its paths and the partial rectangles fit in the radius-4R box, since each Green kernel adds at most R plus a fixed support margin. In particular all differentiated edges still have both endpoints strictly interior.

In differentiating H along the corrected generator, the incidence term contributes at most CR⁻⁴ times the sum norm CR. At each face the coefficient sum over the path to its base is bounded by C times the sum of (1+j)⁻³ over j≥0. This is because the ordered path increases the absolute coordinate sum by one per edge. The bounded chart corrections involve only the fixed graph. After division by √β the frame contribution therefore has degree-one size Cβ⁻¹ᐟ². The crude H and r bounds of degree two suffice when one H is already present. For an invariant first test, equivariance of the Gaussian Stein vector gives zero mean of each component under Γ, by semisimplicity. The second scalar test need not be invariant, since its Stein identity uses no further fixed-vector cancellation.

For one bracket [Z,B_f], integrating the force term of B_f once differentiates Z to a scalar multiple of a plus a degree-one error of size Cd_f. For a link this scalar includes the two path incidences. For an unscaled face it is the direct oriented incidence, and the frame derivative is itself of size Cβ⁻¹ᐟ². The multiple of a vanishes in [D_{e,a}Z,a]. The derivative of the test is confined to the finitely many links of the original loops since X uses the actual holonomy based at zero. On those links the Green weight costs Cρ_f⁻³. On the cutoff support the chart right inverse changes ∂_v h(X) to 𝒟_v(h(X))/√β exactly. A second integration by parts bounds the normalized action derivative by a degree-one bound of size C. The derivatives of the cutoff, right inverse, local derivative coefficients and remote unscaled Z cost C/√β≤Cd_f. A remote path meets each individual link at most once, so no path length is lost. Thus the estimate uses only the sup norm of h, and the total term with both Green weights is bounded by Cβ⁻¹ᐟ² times Σ_{j≥1}j⁻⁵ᐟ². The term with one weight costs CRδu_R≤Cu_R². This gives the claimed degree-four bound, including the terms involving the force corrections.

In step 4, retaining the positive single-template kernels until after the operator triangle inequality avoids any need for exponential moments of D_C⁴. The product of 2m fourth powers is bounded by the 4m-th power of the average of the squared chords. Separate the two orientations by convexity before applying the joint exponential moment on the m translates of each fixed template. This gives a uniform bound after taking 2m-th roots in the prescribed fixed-regulator limit. The gain for arbitrary bounded invariant observations still concerns fixed patches at shrinking physical sizes.

## Conditional square estimate and the exponent two thirds

I verified Stack+ 9a97c7cbd20f5a4a5603e668877a123ca2f9ba0e59c44b7c657570bbe98de8c2, screening-third.md SHA-256 eee87f551b2e357c1fd00a09877440c62587081cc1b2525f38a02453609f256b at work/thermal16. The displayed (A),(B) pass. The convolution in dimension four has exponent 3+3−4=2 with no logarithm. Each path uses one edge per absolute radius up to the convention for oriented endpoints. The L⁴ pairing of H_f or the crude cochain error with the three remaining chord variables uses 1/8+3/32<1/4. The angular cancellation of the first derivative gives the claimed powers after summing. In particular the estimates use the conditioning only on the joint expectation, not entrywise control of the conditional moments at each exterior. The following further gain was developed by the relative trace specialist in the course of this review.

### Improved terminal average

Use the same root at zero for all frames, and take a rectangle of faces with sides a,b in directions called E,N and reversals W,S. For the proof let the local southwest corner be the origin of the two coordinates. The original tree to that corner remains fixed. After j full rows and k cells of the next row, use the boundary
\[
 C_{j,k}=E^aN^jW^{a-k}NW^k S^{j+1},
 \quad 0\le k\le a,\quad 0\le j<b .
\]
This uses consecutive path segments from their current position. At k=0 the path reduces to the a by j rectangle, including the trivial rectangle when j=0. The path for k=a agrees after cancellation with the next row at k=0. The ratio \(C_{j,0}^{-1}C_{j,k}=N^jE^kNW^k S^{j+1}\) is a k by one rectangle up to conjugation. Every partial product therefore has chord bounded by a sum of two rectangular chords, hence L¹⁶ norm ≤ Cδ where \(\delta=\sqrt{R/\beta}\).

At consecutive k, the two paths are \(P W N T\) and \(P N W T\) with \(T=W^kS^{j+1}\) and the same prefix P. Thus \(C_{j,k}^{-1}C_{j,k+1}=T^{-1} S E N W T\), the positively oriented face rebased by \(T^{-1}S\). Conjugate every ratio by the same original tree to the southwest corner. The difference between the resulting frame to the face and the original tree to its base has chord bounded by a fixed sum of rectangular chords, with L¹⁶ norm ≤ Cδ. Indeed the former path has a fixed number of monotone coordinate segments. Sort the segments stably by axis, commuting adjacent segments across coordinate rectangles and canceling parallel backtracking. Stability preserves the order of increments in each coordinate, so all intermediate corners lie in the original coordinate box. The sorted path reduces to the original tree. All these rectangles have sides O(R) within the conditioning margin.

The product of the ratios in the indicated order is the whole rectangle boundary. In subtracting the sum of ratio differences from product minus identity, telescope by the prefixes. Multiplication by \(\sqrt\beta\) and projection costs at most Cδ in L⁸ per face, using L¹⁶ on the prefix chord and the scaled face chord. The difference of face frames contributes at most another Cδ per face by the same two norms. The scaled full boundary has norm at most \(C\sqrt{R_j}\) for a,b bounded by \(C R_j\). After the two summations by parts at radius \(R_j\le R\),
\[
                        \|H_{p,R_j}\|_8\le C(R_j^{-3/2}+\delta).
\]
The bound holds for all displaced centers used below. The face rectangles may always start just below the support in the two relevant directions, as in Lemma 3.2.

### Iterating the conditional square estimate

Take dyadic R comparable to \(\beta^{2/9}\) and \(R_j=2^{-j}R\) stopping at a sufficiently large fixed dyadic radius. Let \(\lambda=R^{-3/2}\), \(\delta=\sqrt{R/\beta}\). Then
\[
 \delta\le C\lambda,\qquad R^2\delta^2\le C\lambda,\qquad
 R\delta/\sqrt\beta\le C\lambda^2 .
\]
All moments in the original tilted lemma still hold since \(R^4\sqrt s\le C\beta^{8/9-20}\). Enlarge the center set at each step by \(R_j+C_*\) in maximum norm, starting with the fixed patch. All centers and their cells stay in the radius-4R box for large R since the sum of the radii is at most 2R and the accumulated additive margin is \(O(\log R)\). Use the same exterior, records and tree. Let \(S_j\) be the supremum over the j-th centers and face orientations of
\[
           \|\mathbb E[|\mathcal R_{p,R_j}|^2\mid\mathcal E]\|_4^{1/2}.
\]
Write \(\mathcal R=U+r\) for the bracket sum and degree-three remainder as in the proposal. The crude bound on r in L⁸ is \(CR\delta^2\le C\lambda\). In (A) expand \(B_f\) on the next smaller radius \(R_{j+1}\). By conditional Cauchy followed by ordinary Hölder, the term with \(H_f+\mathcal R_{f,R_{j+1}}\) paired against the three other factors costs at most \(C\delta^2(R_{j+1}^{-3/2}+S_{j+1})\) per pair in L⁴. Indeed the root-mean-square conditional product of the other three variables is bounded in L⁸ by the ordinary L⁸ norm of that product, using three L²⁴ bounds.

The leading derivative on Z still cancels. Its error now uses \(\sum_{e\in T_f}K(e-f)\le C\), so the total cost is \(CR^2\delta^2/\sqrt\beta\), saving a factor R. For the derivative of the other bracket use the shifted convolution in (B), bounded by \(C(1+|e-p|_1)^{-2}\). On any one monotone path each absolute radius occurs at most twice at the lower endpoints of the oriented edges. Since \(|e-p|_1\ge||e|_1-|p|_1|\), the path sum is bounded uniformly even for a displaced center p. Consequently the path part costs \(CR\delta/\sqrt\beta\). For the incident part keep the decay near g. Its total cost is
\[
             C\delta^2 \sum_g K(g-p)(1+|g-p|_1)^{-2}
                              \le C'\delta^2 .
\]
The weak external term \(CR^3\delta^2\sqrt{s/\beta}\) is negligible. Summing the unintegrated term with the two coefficient lists of size O(R) gives
\[
        S_j^2\le C\big(2^{3j}\lambda^2+\lambda S_{j+1}\big).
\]
At the last radius the crude bound is O(1). Dividing by \(2^{3j}\lambda^2\), the normalized \(S_j/(2^{3j/2}\lambda)\) is bounded by backwards induction since its square is at most a constant times one plus the next ratio. Thus \(S_0\le C\lambda\) as required.

### Exact remainder derivative and the last integration

For a local cell near f denote sums of nearby link and face chords by X,Y. Their L³² norms are \(O(\delta)\) and \(O(\beta^{-1/2})\). The local remainder after removing brackets has size \(C\sqrt\beta(X^2Y+XY^2+Y^3)\). Its derivative in the independent link variables with faces held fixed is bounded by \(C\sqrt\beta(XY+Y^2)\); in independent face variables the bound is \(C\sqrt\beta(X^2+XY+Y^2)\). Indeed the connector conjugation minus its constant and first bracket terms is a second-order link remainder times a projected face. Quadratic face terms use the difference between each transported face chord and its untransported skew projection, of size \(C(XY+Y^2)\), times a further face factor. The higher terms have at least three raw face factors. Each factor and its projection is smooth on the compact group. The estimates follow by differentiation of these decompositions, using Taylor in identity charts and compactness elsewhere.

Under a generator \(D_{e,a}\) a raw link has bounded derivative on its path set. A raw face has derivative bounded by CY on its paths plus C at incident links. Thus the differentiated L⁴ bound for each local remainder is
\[
       C\delta\mathbf 1_{\{e\in T_f\}}+
       C\sqrt\beta\,\delta^2\mathbf 1_{\{e\ {\rm near}\ f\}} .
\]
Integrating against the central \(B_p\) as in (4.1) costs
\[
       C\lambda R\delta^2+
       C R\delta/\sqrt\beta+
       C\delta^2\sum_f K(f-p)^2=O(\lambda^2)
\]
apart from the negligible record term. For the first-order brackets retain the same incident summability \(K^2\). The paired H term uses its improved norm, frame cancellation and the incidence sum \(CR^{-3}\). On the central face the first-order derivative contraction vanishes as stated in the proposal, leaving \(O(\beta^{-1})\). This yields the conditional quadratic discrepancy \(O(\lambda^2)=O(\beta^{-2/3})\) in L⁴. The smooth class observable expansion has second-order error \(O(\beta^{-5/3})\). Even the crude cubic mean of size \(R\delta=O(\beta^{-1/6})\) suffices. This step remains an estimate on shrinking physical boxes.

## Stress test of the proposed exponent three quarters

The thermal specialist then proposed keeping the second bracket sum intact, clipping only in the undifferentiated term, and using an extra mixed expectation in the derivative estimates. The following is my independent check of that improvement. Take \(R\asymp\beta^{1/4}\), \(\lambda=R^{-3/2}\), \(\delta=\sqrt{R/\beta}\asymp\lambda\), \(u=R\delta\asymp\beta^{-1/8}\). Then \(\lambda\asymp u^3\), \(R\delta^2\lesssim\lambda,\ R^2\delta^2/\sqrt\beta\lesssim\lambda^2,\ R/\beta\asymp\lambda^2\). The tilted moment lemma still applies by its entropy computation. The row ordering above supplies \(H_{f,R_j}=O_{L^{16}}(2^{3j/2}\lambda)\), since products now use two L³² bounds.

Let \(S_j\) now control the conditional root-mean-square of the bracket sum alone. The unintegrated term in (A) keeps the full second bracket sum \(U_p\). Where \(|Z|\le c/R\), conditional Cauchy and the outer coefficient sum CR give at most
\[
          Cc S_j(S_{j+1}+2^{3j/2}\lambda).
\]
The other event uses \(\|Z\mathbf1_{|Z|>c/R}\|_8\le (R/c)^3\|Z\|_{32}^4\), and L¹⁶ for both remaining factors. On the smaller radii the full crude bound on H plus the cochain remainder is \(C(u+2^{3j/2}\lambda)\), which need not be \(O(u)\) uniformly in j. Nevertheless the total tail is at most \(C_c u^4 u(u+2^{3j/2}\lambda)\le C'_c2^{3j}\lambda^2\). This clipping is after separating the nonforce terms, so no derivative of its indicator is taken.

For smooth local coefficients A vanishing at flat links with bounded first derivatives, \(\|A\|_{16}\le C\delta\), \(D_{e,a}A\) is bounded on its finite union of tree paths and incident links. Expand one face \(B_g\) by the next local cochain identity. Conditional Hölder and the crude bound for the next scale give, componentwise,
\[
 \|\mathbb E[A B_g\mid\mathcal E]\|_4
       \le C(\delta u + 2^{3j/2}\delta\lambda+\beta^{-1/2})
\]
since \(\sum_{e\in T_f} K(e-g)\le C\) also for different centers. In (A) use this estimate on the leading \(c_e a\) in \(D Z'\) against the other Z and \(B_g\). The coefficient sum of these path terms before this improved estimate is \(CR/\sqrt\beta\) by (B). Their total is consequently \(O(2^{3j}\lambda^2)\). Terms with two chord factors need only their raw moments together with the path and incident bounds used above. This gives
\[
       S_j^2\le Cc S_j(S_{j+1}+2^{3j/2}\lambda)
                                  +C_c2^{3j}\lambda^2 .
\]
Choose c so small that \(2^{3/2}Cc<1/4\), then use backward induction on \(2^{-3j/2}S_j/\lambda\) from the last fixed radius. The normalized ratios are uniformly bounded. The remaining cochain terms are \(O_{L^8}(R\delta^2)\), absorbed by λ.

For the last derivative estimate the same mixed bound replaces the crude O(δ) path error. In a bracket [Z,B_f] both the \(D Z-c_e a\) term and the frame term on \(B_f\) are smooth coefficients vanishing at flat links multiplying a component of \(B_f\). In the exact remainder the derivative with respect to a link of the second-order connector correction also has that form. The other path terms have raw bounds \(O_{L^4}(\delta^2+\beta^{-1/2})\), and all direct incident terms retain the previous \(O_{L^4}(\sqrt\beta\delta^2)\) bound. Their coefficient costs are respectively \(CR/\sqrt\beta\) and \(C/\sqrt\beta\) by path and incident summability. Thus the central quadratic error is \(O(\lambda^2)=O(\beta^{-3/4})\). In a smooth class expansion the old cubic estimate O(u) alone now falls short of β⁻¹ᐟ⁴. Replace it by O(λ) by using conditional Cauchy on the improved conditional square of H plus the cochain remainder against two bounded-moment face coordinates, and the same estimate for the conditional mean. Incidence and local derivative errors then suffice as before.
