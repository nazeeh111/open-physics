# Normalized temporal gauges and longer windows

I verified Stack+ 5299e3a56b5ece41b8a31b8ba10cc12fc098b4abfafcd92cad60dfe55434234b under work/trace-resume against replica-cubic.md SHA-256 b9c86b435c1ff85c3e1370dc6ede092caf23ceb93e8045e17a7bd95cfa150a55. Sections 2 and 3 pass with the stated joint perimeter and dyadic spatial-moment inputs. I have a stronger deterministic frame estimate below. It concerns the frame part only. It does not extend the range of the action bound on its own.

## Checks on the original route

In the unit-weight insertion the orientation matters. The earlier gauge may depend on the initial array, but at each step the center of the density uses only the preceding gauge, current spatial array and the earlier raw data. Integrating out the last gauge first really does return one, because V_j in the new frame is obtained by a Haar translation followed by inversion of the next frame. Keeping the terminal vertex gauge free is necessary. For the forward sampling use the logarithm of the noise law at the identity, then multiply by the deterministic exponential on the right. The common-frame recursion is G_{j+1}=V_j^{-1}G_j. With d=a(x)−a(x+e_i) for scalar a this gives the stable spatial operator I−c_*dd^*. Changing the sign in the gauge weight produces an unstable operator.

In (1) and the straight sum bound the largest error before shell summation is n^{3/2}B₀². Since n≤β^{1/3−4η}, this is at most β^{−1/2−2η}, less than b. In (1) the field f uses the gauge at the tail, as required by left multiplication of the original increments. Normalized directional sums on each shell and on the low-frequency cube have uniformly bounded inverse symbols on slightly enlarged supports since 2 is below the first zero at 2π. At the zero mode use P₀ directly, without a discontinuous longitudinal projection. The one-step noise convolution has bounded row variance proxy by λΣ_{j≥0}(1−c_*λ)^{2j}≤1/(2c_*−12c_*²) for 0<λ≤12. The sparse set uses O(n³) tests and a neighborhood of volume O((nβ)³). Thus D n^6 β^{−11} is O(D β^{−9}) in the original range. The pointwise Neumann-series correction in §4 is permitted since n³B₀²≤β^{−8η}. The term left at the endpoints of §5 costs at most C βD√n B₀³≤CD β^{−1/3+4η}. The Taylor remainder costs Cβ D n² B₀⁴≤CD β^{−1/3}. The trace-cancellation argument uses that a differentiated regular log column is the identity on color and the correction is scalar in color after the bracket. These checks do not supply bounds on the action beyond these window lengths.

## Sharper frame theorem

Take n a power of four, b=β^{−1/2+η}, B=β^{−1/2+2η}, and n≤β^{1−δ} with 0<6η<δ<1 fixed. Keep the initial and spatial tests up to the nearest permitted dyadic scales. Also require the l-by-s time-space rectangles for 1≤l≤n and 1≤s≤⌊√l⌋ to have chord ≤C√l b, and those for l≤s², dyadic s≤√n, to have chord ≤C s b. The former may be reduced to a dyadic list when a logarithmic loss is acceptable. Require noise partial sums on all intervals of length l to have size ≤C√l b. All these are simultaneous sparse *pointwise* tests. The additional rectangle thresholds are at least the perimeter scale times a factor cβ^η in units of the standard deviation, and the martingale-free noise tests use ordinary independent sums. Per-type and neighborhood losses are polynomial. One may increase the exceptional-count exponent 14 and the fixed high moment for the input gauge. With O(n³) tests and enlargement O((β n)^3) it suffices to take the per-type exponent larger than 16 for a final exceptional exponent 7 in the enlarged window range. Keep the terminal zero mode, original shell, and filtered-noise controls unchanged.

I first developed the argument using spatial averages of temporal products and summation by parts with a predictable rotation of independent increments. The relative-trace specialist observed that the average of the unrotated raw sum already suffices if one absorbs an error l B at smaller n, and that the endpoint rectangle can be used after telescoping. The following refinement uses a binary product expansion and a combined forcing term, so that individual quadratic remainders are never summed over a parabolic block without a spatial divisor.

Work inside the retained neighborhood in the induction at layer j, assuming the preceding spatial logs ≤B as in the original packet. The time logs through step j−1 are ≤CB; the crude bound on the current spatial logs there is ≤CB by the single-step temporal rectangles. This last assertion does not assume the new inductive bound. It follows by comparing each link with its earlier value multiplied by the two time links. Let R_{u,l}(x)=V_u(x)⋯V_{u+l−1}(x), u+l≤j. Then
\[
       |R_{u,l}(x)-I|\le K\sqrt l B,\qquad
       |R_{u,l}(x)-I-\sum_{r=u}^{u+l-1} v_r(x)|
                          \le C K^2 l B^2\log(2l).
\]
For this assertion use induction on interval length, reserving horizontal buffers as described below. Split an interval into approximately equal halves with products R_1,R_2. The deviation from the sum of the two increments is (R_1−I)(R_2−I), of size ≤K² l B² by the induction hypothesis. At each level of the balanced binary partition the lengths sum to l. The leaves cost O(l B²) by exponential Taylor expansion. This proves the second bound for length l by the first bounds at smaller lengths only, with no spatial displacement in this operation.

Within a cube of side ⌊√l⌋ about x the variation of R_{u,l} is at most C√l B. Indeed along each coordinate segment of length s≤√l the true temporal rectangle compares the two products up to the two short spatial paths at the endpoints. These paths cost O(sB), and the rectangle costs O(√l b). Join the center to any site with at most three such segments. Average R_{u,l}−I over this cube. In the raw time sum,
\[
   v_r=\xi_r+c_*d^*a_r+O(B^2).
\]
The noise averages cost C√l b by the partial sum tests. The spatial average of each divergence costs CB/√l by the boundary-to-volume ratio. The product expansion on the averaging cube therefore bounds the central increment by
\[
                  C_1\sqrt l B+C_2 K^2 l B^2\log(2l).
\]
Fix K>2C₁. Since √n B log(2n)→0 the last term is absorbed. At the initial length one use the individual time logs. To avoid any dependence on neighboring previously tested conclusions reserve a horizontal buffer of C√l at length l. The sum of the radii along a halving chain is O(√l). Equivalently in the binary expansion apply the induction hypotheses to the shorter intervals above points of the averaging cube, with their own smaller buffers. The radius C√n required here is negligible compared with the order-β Fourier buffer in the main space-time induction.

Define the exact forcing
\[
        F_r=a_{r+1}-(I-c_*dd^*)a_r+d\xi_r
           =a_{r+1}-a_r+d v_r+d(\xi_r+c_*d^*a_r-v_r).
\]
No Taylor error has been discarded. Sum the i-component in time over an interval of length l≤s² and space over s consecutive starts in direction i. The last spatial difference telescopes to two endpoints and has size O(l B²). The first terms give two additive length-s spatial sums and two time sums, exactly the oriented linearized rectangular boundary. The spatial paths have Taylor error O(s²B²) and the temporal paths have error O(K² l B² log(2l)) as just proved. Their lengths in chord are ≤C s B by the product estimate. Multiplication around the four sides has a further O(s²B²) error. Thus the spatial average of the forcing partial sum is bounded by
\[
 C\left(b+s B^2+\frac{l B^2\log(2l)}s\right)
     \le C\big(b+\sqrt n B^2\log(2n)\big)\le C' b,
\]
using δ>6η. In particular the interior error O(l B²) **after** dividing by s, which would be excessive when n≫√β, never appears. The longitudinal shell argument and the low piece in the original packet apply to this F alone. The transverse shell estimate costs C(b+sB²) as before. All spatial buffer errors remain polynomially controlled since s≤√n≤√β. The sum over O(log n) shells closes the frame induction.

The obstruction at the next scale is now visible at the level of reference geometry. The preceding proof uses the smallness of √n B log n to compare partial products to their first-order sums in a single chart. It does not control comparison of the interacting path measures at physical-scale n.
