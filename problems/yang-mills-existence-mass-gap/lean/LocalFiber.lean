import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite components of "Local Euclidean words at a prescribed momentum
and vacuum mass thresholds". The rotation continuation, momentum density
and limiting arguments are analytic and remain in the manuscript.
-/
noncomputable section
namespace LocalFiber

/-- Balancing the compact Fourier integration cost and the shell tail. -/
theorem cutoff_balance {R z C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hz : R^4*z ≤ 1) :
    C*(R^3*z + R⁻¹) ≤ 2*C/R := by
  apply (le_div_iff₀ hR).mpr
  calc
    _ = C*(R^4*z+1) := by field_simp; left; ring
    _ ≤ C * (1+1) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

/-- The imaginary rotation on the heat and spatial variables
induces opposite off-diagonal signs in the frequency transform. -/
theorem rotation_sign (E k t x c s : ℂ) :
    -(t*c+Complex.I*x*s)*E + Complex.I*(x*c-Complex.I*t*s)*k =
      -t*(E*c-k*s)+Complex.I*x*(k*c-E*s) := by
  linear_combination -t*s*k * Complex.I_sq

/-- One boost factor preserves invariant mass squared. -/
theorem mass_square (E k c s : ℝ) (h : c^2-s^2=1) :
    (E*c-k*s)^2-(k*c-E*s)^2=E^2-k^2 := by
  calc
    _ = (E^2-k^2)*(c^2-s^2) := by ring
    _ = _ := by rw [h, mul_one]

/-- Strict time orientation at every positive-energy point. -/
theorem boost_positive {E k c s : ℝ} (hE : 0 < E) (hk : |k| ≤ E)
    (hc : |s| < c) :
    0 < E*c-k*s := by
  have h : k*s < E*c := calc
    _ ≤ |k*s| := le_abs_self _
    _ = |k| * |s| := abs_mul _ _
    _ ≤ E * |s| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ < E*c := mul_lt_mul_of_pos_left hc hE
  exact sub_pos.mpr h

/-- The differential of the momentum map at zero rapidity is nonsingular. -/
theorem jacobian_nonzero {E : ℝ} (h : 0 < E) :
    (-E)^3 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h.ne')

/-- Exact total momentum after rounding the other labels. -/
theorem last_frequency {ι : Type*} (s : Finset ι) (q : ℝ) (x y : ι → ℝ)
    {η : ℝ} (h : ∀ i ∈ s, |x i-y i| ≤ η) :
    |(q-∑ i ∈ s, x i) - (q-∑ i ∈ s, y i)| ≤ s.card * η := by
  rw [show (q-∑ i ∈ s, x i) - (q-∑ i ∈ s, y i) =
    -((∑ i ∈ s, x i)-(∑ i ∈ s, y i)) by ring, abs_neg, ← Finset.sum_sub_distrib]
  have k := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at k
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) k

/-- Scalar frequency splitting survives the two independent rounding errors. -/
theorem split_error {a b x y η : ℝ} (h : 3*η ≤ |a-b|)
    (ha : |a-x| ≤ η) (hb : |y-b| ≤ η) :
    η ≤ |x-y| := by
  have h₁ := abs_sub_le a x b
  have h₂ := abs_sub_le x y b
  linarith

/-- A positive low-energy margin survives the delayed upper tail. -/
theorem delayed_margin {m l r h C x y : ℝ}
    (hm : 0 < m) (hx : 0 < x) (hl : r < l)
    (tail : C*y < m*(l-r)*x)
    (bound : m*(l-r)*x - C*y ≤ h) :
    0 < h ∧ 0 < m*(l-r)*x := by
  exact ⟨(sub_pos.mpr tail).trans_le bound, mul_pos (mul_pos hm (sub_pos.mpr hl)) hx⟩

variable {ι : Type*}

/-- If a single phase satisfies all inequalities, the same phase works
for every sum of tests. -/
theorem common_phase (s : Finset ι) (D : ι → ℝ) (h : ∀ i ∈ s, D i ≤ 0) :
    ∑ i ∈ s, D i ≤ 0 := Finset.sum_nonpos h

/-- A finite covering family remains a strictly positive test when
its total uniform approximation error is below its margin. -/
theorem uniform_cover (s : Finset ι) (a b : ι → ℝ)
    {c : ℝ} (lower : c ≤ ∑ i ∈ s, a i)
    (small : ∑ i ∈ s, |a i - b i| < c) :
    0 < ∑ i ∈ s, b i := by
  have h := Finset.sum_le_sum (s := s) (fun i _ => le_abs_self (a i-b i))
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- Every average against one common squared marker dominates the minimum. -/
theorem marker_bound (s : Finset ι) (w D : ι → ℝ) {c : ℝ}
    (low : ∀ i ∈ s, c ≤ D i) (den : 0 < ∑ i ∈ s, w i ^ 2) :
    c ≤ (∑ i ∈ s, w i ^ 2 * D i) / (∑ i ∈ s, w i ^ 2) := by
  apply (le_div_iff₀ den).mpr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (low i hi) (sq_nonneg _)

#print axioms cutoff_balance
#print axioms rotation_sign
#print axioms mass_square
#print axioms boost_positive
#print axioms jacobian_nonzero
#print axioms last_frequency
#print axioms split_error
#print axioms delayed_margin
#print axioms common_phase
#print axioms uniform_cover
#print axioms marker_bound

end LocalFiber
