# Refinement of the uniform Wilson pressure to order β^{-1/2}

I checked the proof of work/channel14/wilson-circles.tex at SHA-256 a707266d18e6ed0b2bdd3479e29489846c7c85cffe54b37dc90e0bda97883fdb, project-root Stack+ 0f662e9d058b8c19f42c84633c408d7422a96fd32d8906023f77d0465622d5e3, and the identity specialization of work/channel14/cold-bridge.md, SHA-256 b4c2018223f762920dec757ac32c872a82b783838a4743c8e805ad194dca880e, root packet 7d2ab137309590544ccc8ab31a614e38faa3f75414bd5ea123afb0cff1724623. The following replaces the volume error by C N σ, where σ=β^{-1/2}. It suffices to take β sufficiently large, H≥β^{1/4}, R≥1 arbitrary. Constants depend on the fixed group, faithful action metric, and class function. The lower comparison uses only the raw identity bridge calculation and requires no normalized transfer pressure assertion. For H≥Cβ that calculation is the simplest. An extension at the end treats the whole range H≥β^{1/4}.

## Upper bound

Keep the definitions A(γ), E_f, F of wilson-circles.tex. Fix r=√σ as the link-window radius. Take a second scale τ=σ^{2/3} for the good plaquette threshold and the low spectral cutoff. Thus r²=σ≪τ≪r and τ^{3/2}=σ. First use the original low-field restriction V≤A₀Nσ². All other terms cost exp(−E_f−N) as in the manuscript. This is absorbed since Nσ≥1. In that low set partition endpoints by the exact subset B of faces with |I−U_p|>τ. Let E_B be the corresponding disjoint multiplication projections. The low compression of A(γ) has norm at most
\[
                   \sum_B\| E_B A(\gamma)E_B\|.
\]
Indeed the full operator is positive semidefinite, so take its positive square root and Cauchy over the orthogonal inputs E_B f. This step is before the near/far split, where truncating kinetic factors could destroy positive semidefiniteness. In the B-diagonal compression every bad face supplies a factor exp(−βτ²/4) at each endpoint. Extract exp(−βτ² |B|/2). Keep the good-face constraints on both endpoints. Since βτ²=σ^{−2/3}, the full sum over B will be paid by this factor.

Now split into the far-link set S and near windows exactly as in §4 of wilson-circles.tex. The costs are exp(CNσ−c |S|/σ). Pick U_* in a nonempty support satisfying both the low-field restriction and the prescribed B constraints. Delete the face rows in B and those touching S. Their count and required stencil codimension cost Cj with j=|S|+|B|. Keep x_e=0 on S in the comparison field. The original support, in the near charts, lies in the following enlarged convex set D: product closed near balls |x_e|≤C₃r, intersected with all retained affine inequalities
\[
     \left| U_{*,p}-I+D_x U_p(0)[x]\right|\le C_4\tau .
\]
Here D_x U_p(0) is just the true matrix derivative on that chart at zero. The error of affine expansion is O(r²)=O(σ) by bounded local derivatives and incidence. Thus D contains the original supports and every retained chord is O(τ) throughout D. No discarded constraint is reinstated. Terms involving S have already been paid for or are covered by the uniform tilt bound with arbitrary values on those links. Retain
\[
   F(U)\le2F_*+C(NRr²+|S|),\quad
   V(U(x))\le V_g(x)+C(Nσ²+jσ)
\]
for the minimum F_* over D at reference S-values and the retained good potential V_g. The second estimate uses the total reference curvature bound together with an O(r) change for each dropped face, with far links fixed. The tilt error after multiplying by γ≤c/R³ is O(Nσ+j). Euclidean kinetic comparison at precision (1−Cr²)β is unchanged.

Take W₀ in ker d_*^* using the compression of X_* on eigenvalues ≥Aτ. Remove the dropped-face stencils, including all far links, to obtain W, losing O(j) dimensions. Throughout the enlarged D,
\[
      \operatorname{Hess}_W V_g\ \ge c X_W,\qquad X_W\ge A\tau I.
\]
Indeed the retained chord differentials after the right tangent rotation have error O(r) as an operator relative to D_* restricted to W. Replace the squared norm by at least half the principal squared norm minus C r²‖h‖² by completing the square. The other term of the Hessian has size ≤Cτ‖h‖² by the improved chord bound. In D_*^*D_* the L_* term among retained stencils is O(τ) at the reference, and all the omitted stencils vanish on W. This proves the assertion with A large. The fixed-slow Cauchy argument of §5 applies to the new convex slices without any change. The Brascamp–Lieb and interpolation constants use only the lifted diagonal of (X_*+τ)^{-1/2}, bounded by that at σ. Thus the same concentration argument gives the log-norm upper by −βV_g at the mean minus the half fast oscillator trace, with error C Nσ. If the slow slice has lower-dimensional support the corresponding Lebesgue integral is zero.

For §6, keep all original notation Y, U, T, J and use the following estimates.

1. For the cochain trace on X+L in §2 take τ instead of r as the low eigenvalue cutoff. On eigenvalues below τ the loss is bounded by
\[
   C N(\tau^2+\tau^{3/2}/R)\le C Nσ
\]
by counting; H√τ≥1. On the rest, the original trace cancellation and squared overlap bound cost C τ^{-3/2}V(U)=Cσ^{-1}V(U). The congruence by the chart differential with singular values 1+O(r²) still costs C Nσ. For R≤β^{1/8} the winding estimate costs C R⁴ V(U)≤C σ^{-1}V(U). In both expressions the dropped part costs C(Nσ+j) by the preceding V bound, and the retained part is absorbed by a small fraction of β V_g. For R>β^{1/8} diamagnetism alone suffices and γF≤C N/R⁴≤C Nσ, so no winding restriction is needed there.

2. The fast block pinch uses the same Hessian comparison as in §6. The d^*T discrepancy from d_*^* is O(r), and its square costs O(σ). The remaining linear chord sum costs a small fraction of β V_g plus C Nσ². As before, bounded diagonals of the embedded inverse square root follow from compression and the Hessian lower bound. The removed block has trace cost O(j).

3. In the low space in ker d_*^* use m≤C N(τ^{3/2}+τ/R). Do not bound the difference of the full squared operators in norm by O(r) here. Instead the unsquared operators (DT,d^*T) and (D_*,d_*^*) are within O(r), so by the squared triangle inequality
\[
  Y\le 2(X_*+L_*)+C r² I.
\]
Consequently \(\operatorname{Tr}Y_l\le C(m\tau+\sqrt{mN}σ)\) and
\[
 \operatorname{Tr}\omega(Y_l)
   \le C(m\sqrt\tau+m^{3/4}N^{1/4}\sqrtσ)
   \le C Nσ .
\]
For the second term use m≤C N τ and τ^{3/4}=√σ. This also covers the thin R=1 case.

4. Keep the *gradient* cutoff K r²=Kσ as in §6. The low gradients cost ≤C Nσ by rank. Above this cutoff one still has B≥cΔ_h, since d^*T differs by O(r) before squaring. The D T Z part has the original O(Nr²)+O(Nσ²(1+log(1/r)+1/(Rr))) cost, bounded by C Nσ. This gradient cutoff differs from the fast cutoff Aτ as required.

Together these give at every fixed B,S the original estimate with error C(Nσ+j), before summing
\[
 (1+\exp(C-c/\sigma))^{3N}
 (1+\exp(C-c/\sigma^{2/3}))^{3N}\le\exp(CNσ).
\]
Thus the claimed upper pressure holds with C Nσ for all R≥1. The proof uses the improved good-face *affine* restrictions at every point of the fixed slow slice and the pre-localization diagonal compression, both essential to this version.

## Lower bound from an identity bridge

For H≥Cβ take n=⌈β⌉ (or n=⌈√β log β⌉ with H≥2n) and use the proof of the raw identity endpoint lower integral, before dividing by ‖A‖^n. The reference background is identically I. All covariant Laplacians there equal the direct sums of b scalar copies, so the entire winding and curvature error of the determinant disappears. There is no need to assume a low temperature relation between R and β if the compact circle is allowed to have large period. Use ℓ=⌈β^{3/16}⌉ boxes in the two long directions and the interior time interval. If R≥ℓ partition the short axis too into intervals of length [ℓ,2ℓ]; otherwise take it whole. The pinned Poincaré estimate is then ≤Cℓ^{5/2} in square-root inverse norm, and the pin count ≤CV/ℓ³. Hence ηℓ^{5/2}≪1 with η=C β^{−1/2}log β, and p logβ≤C Vσ. The Haar and window estimates of §§1–3 of cold-bridge.md retain the same error budget because βη⁴≤Cσ. The determinant endpoints cost C N log n≤C N n σ and the missing-link normalization costs C N log β. This proves
\[
             (\Pi A)^n(I,I)\ge\exp(-n E_f-C N nσ).
\]
On the other hand this diagonal is bounded by \(\|A\|^{n-2}\|(\Pi A)(I,\cdot)\|_2^2\). The one-step row sup is at most exp(C N logβ) from z_β, so division yields \(\log\|A\|\ge-E_f-C Nσ\) without invoking any pressure lower estimate in the construction. The Euclidean action insertion is for all four directions with repeated time-dependent gauges pinned on the two spatial endpoints; there is no spatial stationarity assumption about an input endpoint.

For all H≥β^{1/4}, take n=⌈√β logβ⌉ even when H<n. The sole needed change in the identity reference proof is a bound on the diagonal inverse. The free killed walk diagonal for 1≤j≤n² is at most
\[
       C(j^{-1/2}+H^{-1})^2(j^{-1/2}+R^{-1})\,j^{-1/2}.
\]
This follows from the three spatial Fourier sums and the time Dirichlet sine modes, or the corresponding product heat-kernel integral. Summing over j and adding the geometric tail beyond n² gives C(1+H^{-2}log n+n/(R H²))≤C log β. For example bound the squared parenthesis by 2(j^{-1}+H^{-2}); the tail after n² is bounded by C n² times the diagonal bound there. Pinning only reduces this diagonal. Thus η=C β^{−1/2}log β suffices for the Gaussian cutoff by the same centered convex or Šidák argument, and the Jacobian HS and quadratic traces cost at most C Vη² log β≤C Vσ. All deterministic path lengths for the pins are O(ℓ), the link chart is injective globally as before, and no heat-walk trace comparison with a nontrivial background is required. This extends the stated lower to all R≥1 with H≥β^{1/4}.

The lower argument uses the condition that the reference at both ends and between them is the identity. It is independent of the unproven full endpoint path construction in weakly coupled growing volumes. The proposed uniform estimate is an additional consequence of the pressure and bridge techniques, not a physical continuum claim.
