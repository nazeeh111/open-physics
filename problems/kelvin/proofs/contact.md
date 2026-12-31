# A contact obstruction for arbitrary partitions

**Lower bound.** Let countably many measurable sets of volume one partition Euclidean three-space up to null sets. Count all cell perimeters in the sense of BV, so internal interfaces count twice. For cubes with side tending to infinity, the lower limit of summed relative perimeter divided by cube volume is at least

    (1 + 71/20000) (36 π)^(1/3) > 4.8531.

This also holds for expanding balls by covering their interiors with large disjoint cubes. No connectedness, diameter, stationarity, combinatorics, periodicity or smoothness of chambers is assumed. This bound leaves a substantial gap to the construction. The arithmetic check below is independent of the local-minimum calculations.

## Reduction and notation

Dilate by ω^(1/3), where ω=4π/3. Cells now have volume ω. Cut inside a cube Q. It suffices to prove the estimate asymptotically for *finite polyhedral partitions of the cube with piece volumes at most ω*. Indeed, the countable positive-volume fragments may be grouped into finitely many labels of volume at most ω. For example, use consecutive batches, closing each before it would overflow. Consecutive completed batches have combined volume greater than ω. Relabeling does not increase total relative perimeter by the triangle inequality and lower semicontinuity under countable union. Use polyhedral density for a finite Caccioppoli partition [Braides, Conti and Garroni, Theorem 2.1 and Corollary 2.5](https://arxiv.org/pdf/2105.14530). Volumes converge, as do pairwise interface measures in the cube. If necessary shrink the approximating cube and all its pieces by a common factor tending to one to enforce the cap. The estimates below hold with an explicit boundary error depending only on side length. Equivalently, pass the final continuous inequality maximized over the bulk fraction to the limit on each fixed cube. If relative perimeter is infinite the lower bound is immediate on that cube.

For the finite partition let V=|Q|, v_i=|E_i|, P_i the full perimeter of the piece including its outer trace on the box, P₀(v)=3ω^(1/3)v^(2/3). Write

    d_i = P_i−3v_i,  d_i′=P_i−P₀(v_i),  D=Σd_i/(3V).

Both deficits are nonnegative. We prove a scalar inequality independent of the number of pieces.

## 1. A weighted binary cut

If an arbitrary piece E of volume v is cut into two parts of volume fractions s,1−s, denote the two exterior areas by B₁,B₂ and the single internal area by H. For piecewise smooth cuts, with P=B₁+B₂, C=9/2 and K=233/100,

    (1−s) B₁ + s B₂ ≤ K H + C (P−P₀(v)).                     (1)

For nonzero fractions apply [Lawlor, Theorem 9.1](https://arxiv.org/pdf/1212.4580) with weights C−1+s, C−s, K on the two exteriors and interface. These obey strict triangle inequalities. It is enough to check (1) on the standard weighted double bubble. The zero-fraction cases follow by ordinary isoperimetry. Here is a direct cap calculation that does not require solving the angle equations.

The outer spherical caps lie on opposite sides of the common seam plane. Indeed positive conormal balance forces both signs of the axial component among the three caps, and the cap between the two extreme signed heights is the separating cap. Swap parts and orient the axis so the heights are t+w and −(t−w), w≥0. Normalize length so that the seam radius squared is 1−w², hence 0≤w<1, t>w. Let the separating cap have signed height u in [−(t−w), t+w]. Put F(z)=z³+3(1−w²)z. Signed cap volumes are πF(z)/6 and areas π(1−w²+z²). Thus

    s=[F(t+w)−F(u)]/[2t(t²+3)],    H/π=1−w²+u²,
    (P−P₀(v))/π = d(t)=2(1+t²)−[2t(t²+3)]^(2/3).

The right minus left of (1), divided by π, is

    K(1−w²+u²)+C d(t)−1−t²
      + 2w [(3t²+3−2w²)w−u³−3(1−w²)u] / (t²+3).

It is no smaller for u<0 than at zero, and at u=t+w the claim follows from K>1 and d(t)≥0. At an interior minimum for positive u we have K u=3w (u²+1−w²)/(t²+3), with nonnegative second derivative, implying u²≤1−w². This last bound also holds at zero. Replacing u³ by (1−w²)u and completing the square leaves a lower bound

    K+C d(t)−1−t² + w² [(6t²+6−4w²)/(t²+3)−K−16(1−w²)²/(K(t²+3)²)].

The bracket is concave in w² and its smaller endpoint is at 1 since K(t²+3)≥4. The resulting affine bound in w² is nonnegative at both 0 and 1. At 0 the check amounts, with x=t², to

    [(2C−1)(x+1)+K]³ − 4 C³ x (x+3)² ≥ 0.

The function cube in lower.py verifies this polynomial using rational Bernstein coefficients on [0,4] and a shift on [4,∞). At 1 the bound is C d(t)−(x−1)²/(x+3). Factoring the difference of cubes gives d(t)≥(x−1)²(x+2)/(3(x+1)²), sufficient since C≥3. This proves (1).

## 2. From cuts to mismatches

Let W be a smooth vector map on the closed polyhedral piece E, and ξ uniform in E. For h>0,

    integral_∂E Eξ min(h, |W(x)−W(ξ)|)
       ≤ (2K/√3) integral_E |DW|_F + (1+√2) C h (P−P₀(v)).     (2)

Here the subscript F denotes the Euclidean norm of the matrix entries. Choose a uniform unit direction e and cut into the two colors of alternating stripes of width b=(1+√2)h/2 in e·W, with uniform phase modulo 2b. For almost every phase the finitely many levels meeting E are regular on all strata, so (1) applies. The mismatch probability integrated on the exterior equals the left of (1). Averaging the internal area gives b⁻¹ times the integral of |(DW)ᵀ e| by coarea, hence at most the integral of |DW|_F/(b√3).

Two vectors distance r apart differ in color with probability t⁻¹∫₀ᵗ dist(y,2ℤ) dy, t=r/b, by uniformity of the scalar projection in [−r,r]. This equals t/2 for t≤1 and is at least √2−1 for t≥1. On [1,2] it is at least 1/2. On [2n,2n+1] for integer n≥1 it equals (n+(t−2n)²/2)/t, at least √2−1 by completing the square, and on the following half-period it is at least 1/2. Thus 2b times the probability dominates min(h,r), proving (2).

## 3. Transport with separate bulk and boundary errors

Take the Brenier transport T_i from the normalized volume on E_i to the normalized unit ball, extended as the gradient of a convex 1-Lipschitz potential on space. The a.e. derivative is symmetric positive with determinant ω/v_i≥1 on the piece. These are the transport facts used in [Figalli, Maggi and Pratelli, proof of Theorem 2.3](https://people.math.ethz.ch/~afigalli/papers-pdf/A-mass-transportation-approach-to-quantitative-isoperimetric-inequalities.pdf), by scaling. One may take the supremum of the supporting planes with gradients in the closed ball to make the extension. Mollify with a smooth nonnegative approximate identity to obtain T_i^ε of norm at most one with positive semidefinite derivative M. Both map and derivative converge a.e. to the map and the density of its derivative measure. The following estimates use no regularity of the boundary values of the original transport.

Let ν be the outward normal, τ=tr M−3 and τ₊=max(τ,0). The integral of its negative part tends to zero by bounded convergence. Along a subsequence write B for the limit of Σ∫τ₊/(3V). The divergence theorem for the smooth transports gives 0≤B≤D and

    lim Σ∫_∂E (1−ν·T^ε)/(3V) = D−B.

Consequently the limsup of Σ∫_∂E |ν−T^ε|/(3V) is at most √[2(1+D)(D−B)] by Cauchy–Schwarz.

For a positive matrix with determinant at least 1 and symmetric, summing

    t−log(1+t) ≥ t²/(2+4t/3),    t>−1,

over its eigenvalue deviations gives |M−I|_F ≤ 2τ/3+√(2τ+4τ²/9). The scalar inequality follows by differentiation on each side of zero. For mollified matrices the positive violation with τ replaced by τ₊ tends to zero in L¹, since it tends to zero a.e. and is bounded by a constant for all positive semidefinite matrices (use |M−I|_F≤tr M+√3 and the bound's linear growth at least 4τ₊/3). Define

    Φ_a(B)=2B/3+√(a B+4 B²/9).

By Cauchy–Schwarz and the transported second moment 3/5, along this subsequence

    limsup Σ∫_E |M−I|_F/(3V) ≤ Φ_{2/3}(B),
    limsup Σ∫_E |T^ε| |M−I|_F/(3V) ≤ Φ_{2/5}(B).

For the latter, multiply the square root by |T^ε|, separate √τ₊, and use ∫|T^ε|² → 3v/5 and |T^ε|≤1.

## 4. Random centers and directional coverage

Independently draw ξ_i uniformly on each piece and put c_i=ξ_i−T_i(ξ_i). Independently retain label j with probability v_j/ω. For a piece i define a random function on the target ball and beyond by

    f_i(z)= min(h, min over retained j≠i of |2z−(c_j−c_i)|).

An empty inner list leaves h. This function is nonnegative, bounded by h and 2-Lipschitz. Conditional on c_i its expected spherical mean is at least h−M_h. In fact, a point distance s from zero depresses this mean by at most

    L_h(s) = (h−d)²(h+2d)/(24s) if d=|s−2|<h, and zero otherwise,

where 0<h<1. This follows by integrating (h−r)₊ against r/(4s) on [|2−s|,2+s]. Sum these losses. Each neighbor has sampling density 1/ω in its own piece including retention, and |c_j−ξ_j|≤1. Since the pieces are disjoint, integration over all space in spherical coordinates around c_i gives

    M_h = integral from 0 to 3+h of 3r² max_{s≥0, |s−r|≤1} L_h(s) dr.

For a fixed realization, the liminf of Σ∫_∂E f_i(T_i^ε)/(3V) is bounded below by the volume-weighted spherical means minus 2Φ_{2/5}(B). To see this, smooth f_i with a nonnegative mollifier, preserving its range and Lipschitz bound. Use the divergence theorem with the field T^ε f_i(T^ε). Its sum of fluxes is at most the corresponding sum of boundary integrals. Replace M by I in the divergence. The lost negative part from τ times f tends to zero. The other error is at most 2 |T^ε| |M−I|_F. The replaced integral converges to the integral of div_z(z f_i(z)) over the ball times v_i/ω, or three times volume times the spherical mean. Remove the smoothing by uniform approximation. Fatou's lemma gives the expected lower bound.

At a wall shared by i,j where j is retained, write W_i^ε(x)=x−T_i^ε(x). Then

    |2T_i^ε−(c_j−c_i)| ≤ |T_i^ε−ν_i|+|T_j^ε−ν_j|
                          +|W_i^ε−c_i|+|W_j^ε−c_j|.

This uses the opposite normals on the wall. Bound f_i by the sum with each term capped at h. Apply (2) to the last two terms, since replacing c_j by W_j^ε(ξ_j) costs o(1) in expectation by dominated convergence on this fixed finite partition. The first two terms use the boundary error above. Each side's contribution occurs at most twice in summing over both directions of the interfaces. A missing neighbor adds at most h times its non-retention probability, giving total cost at most h Σ(1−v_i/ω)P_i. Since

    (1−v/ω)P ≤ (P−P₀(v)) + 3(P₀(v)−3v),

and 2(1+√2)C+1≥3, this combines with the trace penalties. The box exterior costs at most h P(Q). Altogether

    h−M_h ≤ (4K/√3) Φ_{2/3}(B) + 2Φ_{2/5}(B)
             + 2√[2(1+D)(D−B)] + h[2(1+√2)C+1]D + h P(Q)/(3V).    (3)

## 5. The constant

For h=77/125, lower.py uses integer arithmetic on radial bins of width 10⁻⁴. In each s-bin the numerator is bounded above at the smallest d, and s in the denominator below by the left endpoint. Each r-bin takes the maximum over every candidate s-bin. The weights integrate 3r² exactly. With D≤71/20000, the arithmetic test splits [0,71/20000] into 5000 intervals for B and bounds every increasing term at its right endpoint and D−B at the opposite endpoint. Upward square roots use integer square roots plus one last unit. The gap between the left and the first four right terms in (3) exceeds 0.00187. This is impossible for large cubes.

Finally full perimeters in Q differ from summed relative perimeters by P(Q), negligible after normalization. Undoing the dilation gives the claimed result. The last numerical comparison uses rational alternating bounds in Machin's formula. This lower bound uses no claims about which foam attains the infimum.
