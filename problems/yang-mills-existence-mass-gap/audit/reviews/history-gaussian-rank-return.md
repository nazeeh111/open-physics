# Gaussian history comparison and the 21-dimensional leading term

I verified project-root Stack+ 0dc9b2dcf1226025e267d1f1959212329154f1a28ac41ca9ed241113c2676908. Part II passes under the stated Part I comparison, history kernels and metric and symbol hypotheses. The last paragraph proves the upper approximation rank. I give an independent lower argument below, with bounded invariant tests. It certifies sharpness for the stated whole-link or whole-history observations. No lower rank conclusion for an arbitrary lossy subchannel of the history is implicit.

## Precision and separated Green kernel

For the vertex gradient symbol d₀ and curl d one has d*d+d₀d₀*=λI. The map d*K d kills the gradient direction and acts on its orthogonal complement. Adding d₀d₀* and applying both curls to its inverse gives the same covariance M as the pseudoinverse formula in uv-windows.tex §3. The lower bound there gives D≥c ℓ^{-1} λ I, and K(0)=I with the weighted row bounds gives D=λ I+O(ℓ^C λ^{3/2}). Thus
    D ≤ C(λ + ℓ^{C'} λ²) I
by Young's inequality, allowing C' to increase. No evenness of the individual K entries is required.

On the punctured dual cube ∇^s(D^{-1}−λ^{-1}I)=O_s(ℓ^{C_s}|p|^{-1−s}) from that identity with the exact resolvent remainder and ellipticity. A spatial difference of order i multiplies by a symbol vanishing to order i. On the dyadic scale u the Fourier bound on the difference kernel is C ℓ^{C_s} u^{3+i}(1+u|z|)^{-s} for s>3+i. Summation gives C ℓ^{C_s}|z|^{-3−i}. The λ^{-1} term has the corresponding leading |z|^{-2−i} bound without a logarithmic factor. A finite number of orders is needed through the remainder estimate. Taking D in r≥ℓ^D sufficiently large absorbs all the fixed polylogarithms for |z|≥cR.

## Whitening and Hilbert–Schmidt norms

For a finite linear map L on the link variables use U=(L C L*)^{-1/2} L C^{1/2}, restricted to its output image. Its rows belong to ℓ² because C(p) has locally integrable matrix entries at the origin. Thus UU*=I there. Even though C^{1/2} is unbounded on the full space, the identity U D^{1/2}=(L C L*)^{-1/2}L follows as a Fourier multiplier identity of bounded operators since D^{1/2}(p) cancels C^{1/2}(p) off a null set. A rank loss in the finite linear map is handled by restricting to its image. This representation applies on the shell with L restriction of the whole potential as well. The kernel J coincides with the required covariance after applying the two L maps because constants are gradients on each small box, and no y subtraction is made for a shell. Cutoffs must equal one on all links used by the local trees. The smooth shell cutoff can be supported in a slightly larger separated annulus.

In the two-box case the double telescoping costs r r' R^{-4} before differentiation. Pure x differences of order i≥1 cost O(r' R^{-3−i}) after the remaining y subtraction, and the same estimate holds with x,y interchanged. Mixed differences of orders i,j≥1 cost O(R^{-2−i−j}). Finite product rules with the cutoffs give the common bound C r^{1−i}(r')^{1−j}R^{-4}. For a shell take r'=R, using only the x subtraction. The square root of the pair support count is O(r²(r')²). Plancherel after both precisions uses the sum of squared norms of mixed orders (1,1), (1,2), (2,1), (2,2), with one extra factor ℓ^C per second difference in each variable. Relative costs of second differences are therefore at most O(ℓ^C/r²) and O(ℓ^C/(r')²) in squared norm. These are bounded in the stated window. The two coisometries yield the Hilbert–Schmidt bound Cα. The same calculation holds for the remainder.

If expanding only in the smaller variable x, retain
    ∑_j (x−a)_j [Δ_{x_j} C(a−y)−Δ_{x_j} C(a−b)]
for two boxes. In the shell case omit the b term. In orders zero and one the Taylor remainder gains r/R by a further discrete telescoping, including the paired difference in y if j=0 there. At order two the affine part vanishes and the next power of R in the actual difference gives that gain directly. Thus the relative error is O(min(r,r')/R) for boxes and O(r/R) for a shell. On the restricted input, an affine potential in x has constant curl. Its tree-fixed image depends only on that curl because a curl-free additive potential on the box is exact. This gives the claimed output space with six copies per color.

## Gaussian expansion and invariance

Whitening is color scalar. In orthonormal Hermite bases of the two standard Gaussian spaces the joint density relative to the product has block Sym^j(T) in degree j on both sides and zero mixed degrees. For example take a real singular-value decomposition of T and multiply the scalar Mehler expansions. If ‖T‖_HS<1, the sum of squared Hilbert–Schmidt norms of these blocks is bounded by ∑‖T‖_HS^{2j}. This also proves convergence in L² and identifies the expansion through Gaussian generating functions. Restriction to symmetric tensors cannot increase the tensor Hilbert–Schmidt norm. The degree-two perturbation costs at most (‖T‖_HS+‖T₀‖_HS)‖T−T₀‖_HS. The full tail from degree three costs O(α³) in L², hence in L¹, and α≤C min(r,r')/R absorbs it into the required tolerance.

Each local Haar restoration is invariant under simultaneous adjoint action at that region. Thus the degree-one block vanishes after applying its kernel, and the quadratic block factors through the averaged invariant part on the chosen inner side. The invariant bilinear forms on the compact simple Lie algebra are spanned by its metric, since its complexified adjoint is irreducible. There are no invariant antisymmetric bilinear forms. Consequently Sym²(ℝ⁶⊗𝔤) has invariant subspace Sym²(ℝ⁶)⊗span{metric}, of dimension 21. Borel observation kernels contract total variation and map product signed measures to product signed measures. If the joint-law error is δ, the change after subtracting marginal products is at most 3δ by telescoping. The additional history kernels have the same contraction property. The inequality 9γ<ν/8 makes the local comparison tolerance negligible even at the smallest algebraic rank-error scale R^{-9}.


## Sharp rank by 21 bounded probes

Let φ be a fixed nonnegative smooth bump supported strictly inside the unit cube with positive integral and define
    Z_{r,a} = r^{-2} ∑_u φ((u−a)/r) F(u)
on the six face components of the additive Gaussian curl in the first box. Use the analogous Z' for the second box. Normalize the metric on colors as in the action. Each test uses only the field within its region and has a single common local frame.

Its component variances are uniformly bounded. In Fourier space the scalar smearing tends to zero away from the origin with bound C_j r²(1+r|p|)^{-j}. On |p|≤c ℓ^{-C}, K(p) is bounded below by a fixed positive constant by K(0)=I, and hence so is the upper control of the curl covariance there. On the complement use M≤Cℓ and the arbitrarily high decay with r≥ℓ^D. No lower estimate for this single-box covariance is necessary. At spatial vector z of length comparable to R the leading curl kernel on six orientations is
    (π²|z|⁴)^{-1} Λ²(I−2 z z^t/|z|²)
with an O(ℓ^C |z|^{-5}) remainder, by §4 of uv-windows.tex or by applying the two Fourier curls to 1/(4π² |z|²). The exterior square of the orthogonal reflection is orthogonal. Summing with the two smears gives cross-covariance M_{12} per color with
    c α ≤ s_min(M_{12}) ≤ ‖M_{12}‖ ≤ C α
for sufficiently small (r+r')/R and large enough ℓ, since the absolute shape error is O(α[(r+r')/R+ℓ^C/R]) and each positive weight sum is comparable with the corresponding squared radius.

Take the 21 vectors u=e_i and u=e_i+e_j for i<j in six dimensions, and use ψ_u=exp(−|u·Z|²) and ψ'_v defined in the same way. They are bounded by one and invariant under simultaneous conjugation. Set m_{uv}=u^t M_{12} v, A_u=1+2 Var((u·Z)_1) and B_v similarly, where one color coordinate is used. Gaussian integration in b₀=dim G independent colors gives
    Cov(ψ_u,ψ'_v)
       = (A_u B_v−4 m_{uv}²)^{−b₀/2}−(A_u B_v)^{−b₀/2}
       = 2 b₀ (A_u B_v)^{−1−b₀/2} m_{uv}² + O(α⁴).
The leading matrix is the product of two uniformly invertible diagonal matrices, the two fixed basis matrices u↦u u^t in Sym²(ℝ⁶), and Sym²(M_{12}), up to the scalar factor. Its smallest singular value is at least c α². The O(α⁴) error is smaller for a sufficiently small radius ratio.

For the link tests first fix the local tree by group multiplication from a common root, then take the scaled small-chart logarithms of the free links and compute the additive curls. Define the test arbitrarily in [0,1] on a chart failure, with the failure event chosen conjugation invariant. The Gaussian tree representatives are recovered up to simultaneous conjugation on the good chart. A simple uniform tail estimate uses the bound O(r²) on the area of every tree cycle filling, with bounded multiplicities, and M≤Cℓ. The variance of each free log is at most C ℓ r², so the chance of leaving the fixed chart after dividing by √β is smaller than every power of b in these windows. The joint law comparison then changes each entry by O(b^{-ν/8}), negligible against α². Gauge averaging has not lost the leading quadratic space in this construction. The same lower bound for a whole history follows by testing only its level-i links. A shell containing a radius-cR box can use that box as its second probe, giving the shell power as well.

Any signed decomposition into at most 20 product measures yields a 21 by 21 test matrix of rank at most 20. If its variation error is δ, each matrix entry changes by at most δ, hence the operator norm changes by at most 21δ. The singular-value lower bound forces δ≥c α²/21. This proves sharpness of the rank 21 at any error of strictly smaller order under the specified inputs. It does not imply that the exact connected measure has finite rank.
