# Tensor moments and the logarithmic threshold

The thermal specialist verified Stack+ packet
567c265499dfdbad5978e1e45b2863acfbe88085156b0b14081e9c44cde8df31
at work/physical16 with --current. I read joint-jets.tex, SHA-256
6636de6687c3f046de81d00b7b4f7390711bd9cc943f9a214cb29e226ca05229,
with attention to sections 4–6. This bounded review concerns the
tensor two-point results only.

I found no blocking defect in the moment equivalence, the uniqueness
threshold or the construction above that threshold.

1. The eigenvalues of the Euclidean matrix B are zero and three copies
   of −u. Consequently the double-index trace of the tensor polynomial
   is (Tr B)²/2 + Tr(B²)/6 = 5u². Thus no tensor component can conceal
   the scalar subtraction constant. All ordinary moments are forced by
   expansion at infinity after this constant vanishes. Conversely the
   finite remainder of geometric division is controlled with any number
   of derivatives by the absolute moments. In four Euclidean dimensions
   polar measure supplies u du, the tensor supplies u², and differentiation
   of total order 2j supplies u^j. The contracted j-fold Laplacian has
   a nonzero angular factor. Finite radial division leaves (−s)^k times
   the log difference with k=j+3. The log R contribution cancels and the
   error from log(1+s/R) is bounded by the next absolute moment divided
   by R. This explains the lower logarithmic power index 3.
2. In the open right half-plane the only fourth root of a positive s is
   positive real. At that root the quotient in J tends to 1/s by the
   derivatives of numerator and denominator. The other roots lie outside
   or on the boundary. Using 4 Log w without reducing the angle is
   essential. For the scaled quotient with v=s/r⁴ near one, the logarithm
   is locally analytic at angle zero and the removable value is bounded.
   For π/4≤|arg w|<π/2 the exact squared denominator has term
   4v sin²(2 arg w), yielding a lower bound of order 1/r on Re w≥1.
   This leaves precisely the stated r^−3 bound. Inserting (s/w⁴)^N
   uses both moment sequences of s³μ rather than ordinary moments alone.
3. The infimum of exp(v/4)/(1+v)^(γ+1) over v≥0 is positive for
   each fixed γ. This justifies the tail optimization with N proportional
   to W(r⁴). The normalized disk logarithmic submean bound at a nonzero
   center and Fatou apply to the nonnegative negative logarithm. The
   boundary measure at w₀ is proportional to dt/((w₀−1)²+t²), so the
   decay conflicts exactly with divergence of the integral of
   1/(t log^γ t) at γ≤1. For inversion, integration of the positive
   partial fraction kernel against the variation measure is finite by
   the same removable quotient. At x=1 the finite weighted measure has
   zero mass. The identity for (1+u)/(x+u) gives its Stieltjes transform
   for x≠1 and continuity supplies x=1. Polynomial approximation in the
   variable (1+u)^−1 gives uniqueness twice. No atom at zero remains.
4. On the closed right half-plane Re Log(e+z)≥1, so its real power
   uses a single branch, and Re(z^−1/2)≥|z|^−1/2/√2. At large radius
   along the imaginary rays the cosine loss is exactly of order
   1/log r for α>0. The relative perturbation O(r^−1/2) preserves this
   strict bound. Contour rotation after s=v⁴ gives factors
   exp(∓2πi(z+1)). Multiplication by 1−cos(2π(z+1)) cancels the
   simple pole at −1 with residue one and leaves derivative 2π².
   The twice-integrated function has that positive value at zero,
   vanishing positive-order jet, and Mellin transform G(z)/(z+1)².
   Absolute convergence at zero in this last interchange requires
   Re z>−1, precisely the range used for the moment identities.
5. The integral vectors against dilates converge to zero by boundedness
   at zero, local integrability of each kernel and eventual monotonicity
   of the tail weight. In finite real dimension their affine hull is
   closed. A finite affine combination therefore attains zero with
   coefficients summing to one, retaining the prescribed value of the
   function at zero. For complex kernels one may explicitly split real
   and imaginary coordinates. Positivity of the interpolated pair is
   recovered by modifying the common baseline on a compact interval
   with a smooth bump. This does not change any difference constraint.

The spin-two construction is a local positive tensor with the stated
contact convention. No translation-generator identification is proved
for that construction, so it does not by itself give a physical
Yang–Mills counterexample or gap criterion.
