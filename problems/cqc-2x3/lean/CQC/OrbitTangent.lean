import CQC.OrbitRates

/-! Supporting lines, including singular first arguments. The reference
point alone must be in the open ball for the differential calculation. -/
noncomputable section
namespace CQC.Orbit
open CQC.Hidden CQC.Entropy CQC.MomentLift Finset
set_option maxHeartbeats 2400000

theorem tangent {S : Set ℝ} {f : ℝ → ℝ} {x y a : ℝ} (hc : ConvexOn ℝ S f)
    (hx : x ∈ S) (hy : y ∈ S) (ha : HasDerivAt f a y) :
    0 ≤ f x - f y - (x-y)*a := by
  rcases lt_trichotomy x y with h|h|h
  · have k := hc.slope_le_of_hasDerivAt hx hy h ha
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at k
    linarith only [k]
  · simp [h]
  · have k := hc.le_slope_of_hasDerivAt hy hx h ha
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at k
    linarith only [k]

theorem signed_identity (x : ℝ) : x*f (x^2) = A x := by
  rw [f,Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy x 0 with h|h|h
  · rw [abs_of_neg h,H,if_neg (neg_ne_zero.mpr h.ne),A,A,← sub_eq_add_neg,sub_neg_eq_add]
    rw [div_neg,mul_neg,mul_div_cancel₀ _ h.ne]
    ring
  · simp [h,A]
  rw [abs_of_pos h,H,if_neg h.ne',mul_div_cancel₀ _ h.ne']

theorem slope_eq (z y : ℝ) : slope z y = y*f (y^2+z^2) := by
  unfold slope
  split
  next h => simp [h,signed_identity]
  next => rfl

theorem log_difference (a u v : ℝ) (hv : v ≠ 0) :
    a*u*(Real.log (a*u) - Real.log (a*v)) =
      a * (u*Real.log u - v*Real.log v - (u-v)*(Real.log v+1)) + a*(u-v) := by
  by_cases h : a = 0
  · simp [h]
  by_cases k : u = 0
  · rw [k]
    ring
  rw [Real.log_mul h k,Real.log_mul h hv]
  ring

variable {ι : Type*} [Fintype ι] {w c s : ι → ℝ} {d x y z : ℝ}

def faced (w c s : ι → ℝ) (z x : ℝ) (i : ι) := w i * mass c s z x i

theorem View.divergence (m : View w c s d) (hy : y^2+z^2 < 1) (x : ℝ) :
    classicalD (faced w c s z x) (faced w c s z y) =
      classical w c s z x - classical w c s z y - (x-y)*speed w c s z y := by
  have zero : avg w c = 0 := m.zeroC
  have e : (x-y) * (∑ i, w i * c i) = 0 := by rw [show (∑ i, w i * c i) = 0 from zero,mul_zero]
  rw [← add_zero (classical w c s z x - _ - _),← e]
  unfold classicalD faced classical speed avg
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [log_difference _ _ _ (m.mass_pos hy i).ne']
  unfold mass
  ring

theorem View.support (m : View w c s d) (hd : 0 ≤ d) (he : d ≤ 1)
    (hx : x^2+z^2 ≤ 1) (hy : y^2+z^2 < 1) :
    (1+d)*classicalD (faced w c s z x) (faced w c s z y) ≤
      2*d*(qubit z x - qubit z y - (x-y)*y*f (y^2+z^2)) := by
  have deriv : HasDerivAt (objective w c s d z)
      (2*d*slope z y - (1+d)*speed w c s z y) y :=
    ((qubit_deriv hy).const_mul (2*d)).sub ((m.classical_deriv hy).const_mul (1+d))
  have h := tangent (m.convex hd he z) (on_chord hx) (on_chord hy.le) deriv
  rw [m.divergence hy]
  unfold objective at h
  rw [slope_eq] at h
  linarith only [h]

end CQC.Orbit
#print axioms CQC.Orbit.tangent
#print axioms CQC.Orbit.signed_identity
#print axioms CQC.Orbit.slope_eq
#print axioms CQC.Orbit.log_difference
#print axioms CQC.Orbit.View.divergence
#print axioms CQC.Orbit.View.support
