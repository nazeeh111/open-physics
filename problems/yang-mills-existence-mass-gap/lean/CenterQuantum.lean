import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Algebraic checks for reduced states on Wilson transfer bands.
The operator limits, geometry and analytic estimates are not encoded here. -/

namespace CenterQuantum

/-- Coordinate count after the interior forest. -/
theorem patch_dimension (e v B : ℕ) (hB : 1 ≤ B) (hv : B ≤ v)
    (he : v ≤ e + 1) :
    e - (v-B) = B - 1 + (e+1-v) := by omega

/-- The good-overlap comparison cancels the common small factor. -/
theorem overlap_bound (n d c t : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hn : n ≤ t) (hl : c*t ≤ d) :
    n/d ≤ 1/c := by
  rw [div_le_div_iff₀ hd hc]
  nlinarith [mul_le_mul_of_nonneg_right hn hc.le]

/-- Telescoping the substitutions in the two steps. -/
theorem two_steps {I : Type*} [Fintype I] (a b a' b' u : Matrix I I ℝ) :
    a*u*b - a'*u*b' = (a-a')*u*b + a'*u*(b-b') := by
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- The seam ratio restores the matrix element after averaging. -/
theorem seam_ratio (a b c d : ℝ) (hb : b ≠ 0)
    (ha : a*b = c) (hd : d = b) : a*d = c ∧ c/b = a := by
  subst d
  exact ⟨ha, (div_eq_iff hb).mpr ha.symm⟩

/-- The squared displacement of one plaquette. -/
theorem face_change (x y : ℝ) :
    (y^2-x^2)/2 = x*(y-x)+(y-x)^2/2 := by ring

/-- Reflection halves the tilt covariance for a spatial cycle. -/
theorem spatial_tilt (x y z : ℝ) (he : x=y) (hs : x+y=z) :
    x=z/2 := by linarith

/-- Reconstruct the energy form from the odd and even time parts.
The squared norm of the temporal pair is twice that of one link. -/
theorem odd_projection (s t p q : ℝ) (h : 4*p = s+2*t+q) :
    4*((s+2*t)/2-p) = s+(2*t-q) := by linarith

/-- The transverse multiplier before integrating the time frequency. -/
theorem time_multiplier (s l : ℝ) (hs : 0 < s) (hl : 0 ≤ l) :
    s + (4-l)*s/(s+l) = s*(s+4)/(s+l) := by
  have h : s+l ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

/-- The spatial average replaces the transverse projection by two thirds. -/
theorem projection_average (x y z : ℝ) (hs : x+y+z ≠ 0) :
    ((1-x/(x+y+z))+(1-y/(x+y+z))+(1-z/(x+y+z)))/3 = 2/3 := by
  field_simp
  ring

/-- Squared norm retained on intersecting an energy and spatial cutoff. -/
theorem window_norm (x y d : ℝ) (hx : 0 ≤ x) (hx2 : 3/4 ≤ x^2)
    (hy : y ≤ 1/2) (hd : x-y ≤ d) : 1/3 ≤ d := by
  have h : 5/6 ≤ x := by nlinarith
  linarith

/-- The scaled trace of the extra upper density controls the domination cost. -/
theorem reference_cost (s t ε C : ℝ) (hs : 0 < s)
    (he : 0 ≤ ε) (ht : t ≤ C*s) : 1 + ε/s*t ≤ 1+C*ε := by
  have h := mul_le_mul_of_nonneg_left ht he
  have h' : ε/s*t ≤ C*ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith
  linarith

/-- The midpoint form factors as a rank-one square root kernel
times a Gaussian of the surplus quadratic form. -/
theorem gaussian_kernel (a c y z : ℝ) :
    -a*((y+z)/2)^2/2 - c*(y-z)^2/2 =
      -a*y^2/4 - a*z^2/4 - (c-a/4)*(y-z)^2/2 := by ring

/-- Cauchy at the dual optimum forces the positive surplus. -/
theorem positive_surplus (a c : ℝ) (ha : 0 < a)
    (hc : a^2 ≤ 4*a*c) : a/4 ≤ c := by
  apply le_of_not_gt
  intro h
  nlinarith [mul_pos ha (sub_pos.mpr h)]

/-- The change of the boundary displacement in a closed product. -/
theorem cyclic_shift (v w x y y₀ : ℝ) :
    (v+x*(y-y₀))-(w+x*(0-y₀)) = v-w+x*y := by ring

/-- Determinant sequence of the anchored cycle precision. -/
theorem cycle_determinant (d : ℕ → ℝ) (h₀ : d 0 = 1) (h₁ : d 1 = 2)
    (h : ∀ n, d (n+2) = 2*d (n+1) - d n) (n : ℕ) :
    d n = (n:ℝ)+1 := by
  suffices ∀ k : ℕ, d k = (k:ℝ)+1 ∧ d (k+1) = (k:ℝ)+2 from (this n).1
  intro k
  induction k with
  | zero => simp [h₀, h₁]
  | succ k ih =>
    constructor
    · rw [ih.2, Nat.cast_succ]
      ring
    · rw [show k.succ+1=k+2 by omega, h, ih.1, ih.2, Nat.cast_succ]
      ring

/-- Weighted moments of the density eigenvalues. -/
theorem moments {I : Type*} (s : Finset I) (r : I → ℝ) (a : ℝ) (n : ℕ) :
    (∑ i ∈ s, r i * (a*r i)^n) = a^n * ∑ i ∈ s, (r i)^(n+1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, pow_succ]
  ring

/-- The finite block analogue of a simultaneous extremal replacement. -/
theorem block_bound {I : Type*} (s : Finset I) (p q : I → ℝ) (l u : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, l ≤ q i ∧ q i ≤ u) :
    l * ∑ i ∈ s, p i ≤ ∑ i ∈ s, p i*q i ∧
    ∑ i ∈ s, p i*q i ≤ u * ∑ i ∈ s, p i := by
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_left (hq i hi).1 (hp i hi)
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_comm u]
    exact mul_le_mul_of_nonneg_left (hq i hi).2 (hp i hi)

/-- If scaled block errors are small on a compact spectral range and
the comparison tail is small, then the whole trace error is small. -/
theorem trace_tail (a b r s ε : ℝ) (h₁ : a+r=1) (h₂ : b+s=1)
    (hs : s ≤ ε) (h : |a-b| ≤ ε) : |a-b| + r+s ≤ 4*ε := by
  have hb := abs_le.mp h
  linarith

/-- The two transforms in the heat-kernel comparison have the same
leading quadratic coefficient in scaled one-link coordinates. -/
theorem one_link (x s : ℝ) :
    ((1/4:ℝ)*(2/3)*s*x^2)/2 = (s/6)*x^2/2 := by ring

/-- Completing the square for the autocorrelation of the boundary kernel. -/
theorem overlap_square (a x y : ℝ) :
    a*(x+y)^2 + a*y^2 = 2*a*(y+x/2)^2 + a*x^2/2 := by ring

/-- A finite rank optimization against arbitrary projection diagonals,
with any tie resolution at the threshold. -/
theorem retained {I : Type*} (s : Finset I) (p q v : I → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i ∈ s, (q i = 1 ∧ u ≤ v i) ∨ (q i = 0 ∧ v i ≤ u))
    (hr : ∑ i ∈ s, p i ≤ ∑ i ∈ s, q i) :
    ∑ i ∈ s, p i * v i ≤ ∑ i ∈ s, q i * v i := by
  have hh : ∑ i ∈ s, p i * v i - ∑ i ∈ s, q i * v i ≤
      u * (∑ i ∈ s, p i - ∑ i ∈ s, q i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rcases hq i hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hp i hi).2) (sub_nonneg.mpr h₂)]
    · rw [h₁]
      nlinarith [mul_nonneg (hp i hi).1 (sub_nonneg.mpr h₂)]
  exact sub_nonpos.mp (hh.trans (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hr)))

/-- Relative order on a spectral subspace where the model is bounded below. -/
theorem projected_ratio (x y u z ε : ℝ) (hu : 0 < u) (he : 0 ≤ ε)
    (hy : u*z ≤ y) (h : |x-y| ≤ ε*z) :
    (1-ε/u)*y ≤ x ∧ x ≤ (1+ε/u)*y := by
  have hv : ε*z ≤ ε/u*y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left hy he]
  have h' := abs_le.mp (h.trans hv)
  constructor <;> linarith

/-- Per-mode Gaussian integral after extracting the ground-state factor. -/
theorem gaussian_eigenmodes (a u v : ℝ) :
    -(u+v)^2/8 - a^2*(u-v)^2/2 - a*v^2/2 =
    -a*u^2/2 - ((a+1/2)*v - (a-1/2)*u)^2/2 := by ring

/-- The generic one-dimensional slice has two distinct roots. -/
theorem dispersion_discriminant (t : ℝ) (ht : 0 < t) :
    0 < (2+t)^2 - 4 := by nlinarith [sq_nonneg t]

/-- The geometric parameter is inside the open unit interval. -/
theorem mode_ratio (a : ℝ) (ha : 1/2 < a) :
    0 < (a-1/2)/(a+1/2) ∧ (a-1/2)/(a+1/2) < 1 := by
  have hp : 0 < a+1/2 := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩

end CenterQuantum

#print axioms CenterQuantum.patch_dimension
#print axioms CenterQuantum.overlap_bound
#print axioms CenterQuantum.two_steps
#print axioms CenterQuantum.seam_ratio
#print axioms CenterQuantum.face_change
#print axioms CenterQuantum.spatial_tilt
#print axioms CenterQuantum.odd_projection
#print axioms CenterQuantum.time_multiplier
#print axioms CenterQuantum.projection_average
#print axioms CenterQuantum.window_norm
#print axioms CenterQuantum.reference_cost
#print axioms CenterQuantum.gaussian_kernel
#print axioms CenterQuantum.positive_surplus
#print axioms CenterQuantum.cyclic_shift
#print axioms CenterQuantum.cycle_determinant
#print axioms CenterQuantum.moments
#print axioms CenterQuantum.block_bound
#print axioms CenterQuantum.trace_tail
#print axioms CenterQuantum.one_link
#print axioms CenterQuantum.overlap_square
#print axioms CenterQuantum.retained
#print axioms CenterQuantum.projected_ratio
#print axioms CenterQuantum.gaussian_eigenmodes
#print axioms CenterQuantum.dispersion_discriminant
#print axioms CenterQuantum.mode_ratio
