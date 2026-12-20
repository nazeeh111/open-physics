import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Spectral geometry and null polarization in Spacelike transfers of a
translation current. Distribution theory, continuation and the actual
Wilson estimates are outside this file.
-/
noncomputable section
namespace SpacelikeTransfer

/-- Use the spatial triangle inequality on the forward cone. -/
theorem invariant_cost {E F R : ℝ}
    (hR : 0 ≤ R) (cone : R ≤ E+F) : R^2 - (F-E)^2 ≤ 4*E*F := by
  nlinarith [mul_nonneg (sub_nonneg.mpr cone) (add_nonneg (hR.trans cone) hR)]

/-- A finite upper cut can give a spurious positive apparent threshold. -/
theorem finite_cut {E F L B : ℝ} (hp : 0 ≤ E) (hl : 0 ≤ L)
    (upper : F-E ≤ L) (bk : B^2 < 4*E*F) :
    (Real.sqrt (L^2+B^2) - L)/2 < E := by
  have q : L^2+B^2 < (L+2*E)^2 := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr upper)]
  have h : Real.sqrt (L^2+B^2) < L+2*E := by
    by_contra! hf
    nlinarith [Real.sq_sqrt (show 0 ≤ L^2+B^2 by positivity),
      mul_nonneg (sub_nonneg.mpr hf)
        (show 0 ≤ Real.sqrt (L^2+B^2)+(L+2*E) by positivity)]
  linarith

/-- Matching the three invariants with perpendicular spatial vectors. -/
theorem oriented {e p2 q2 B : ℝ} (he : 0 < e) (hp : p2 < e^2)
    (h : p2 < q2 + B^2) :
    let r := Real.sqrt (e^2-p2)
    let t := (q2-p2+B^2)/(2*e)
    let s := Real.sqrt (t^2+B^2)
    0 < r ∧ 0 < t ∧ e^2-r^2 = p2 ∧ t^2-s^2 = -B^2 ∧
      (e+t)^2 - r^2 - s^2 = q2 := by
  have hr := Real.sq_sqrt (sub_pos.mpr hp).le
  have ht : 0 < (q2-p2+B^2)/(2*e) := div_pos (by linarith) (by positivity)
  have hs := Real.sq_sqrt
    (show 0 ≤ ((q2-p2+B^2)/(2*e))^2+B^2 by positivity)
  dsimp
  refine ⟨Real.sqrt_pos.2 (sub_pos.mpr hp), ht, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hs,hr]
    field_simp [he.ne']
    ring

/-- Entering the prescribed tail of the hyperbola. -/
theorem tail {e a p2 q2 m2 B : ℝ} (he : 0 < e) (ha : 0 < a)
    (hq : m2 ≤ q2) (hp : p2 < m2+B^2*(1-e/a)) :
    B^2/(2*a) < (q2-p2+B^2)/(2*e) := by
  have h : e*B^2/a < q2-p2+B^2 := by
    rw [show e*B^2/a = B^2-B^2*(1-e/a) by ring]
    linarith
  rw [div_lt_iff₀ ha] at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Existence of the rest frame of the sum even at zero mass. -/
theorem sum_timelike {B x y : ℝ} (hB : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < 2*x + 2*y + B^2 := by positivity

/-- An affine function times the square of the first coordinate is
affine on the unit sphere only for the zero function. These eight
directions suffice. Apply to real and imaginary parts separately. -/
theorem affine_null (a b c d e f g h : ℝ)
    (hp : ∀ x y z : ℝ, x^2 + y^2 + z^2 = 1 →
      x^2*(a+b*x+c*y+d*z) = e+f*x+g*y+h*z) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 := hp 0 1 0 (by norm_num)
  have h2 := hp 0 (-1) 0 (by norm_num)
  have h3 := hp 0 0 1 (by norm_num)
  have h4 := hp 1 0 0 (by norm_num)
  have h5 := hp (3/5) (4/5) 0 (by norm_num)
  have h6 := hp (3/5) (-4/5) 0 (by norm_num)
  have h7 := hp (3/5) 0 (4/5) (by norm_num)
  have h8 := hp (-1) 0 0 (by norm_num)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Conservation of the linear residue alone is insufficient. -/
theorem linear_residue (k2 kc kν cν : ℝ) :
    k2*cν + kc*kν - kν*kc = k2*cν := by ring

/-- Variation bound at the cone vertex divided by the charge scale. -/
theorem normalized_tip {r C a b x : ℝ} (hr : 0 < r)
    (h : x ≤ C*r^3*a + C*r^4*b) : x/r^3 ≤ C*(a+r*b) := by
  rw [div_le_iff₀ (by positivity)]
  convert h using 1
  ring

/-- Testing the input against a preassigned slice. -/
theorem slice_criterion (m a c : ℝ) (hc : c < a)
    (visible : ∀ e : ℝ, m < e → c < e → e < a → False) : a ≤ m := by
  by_contra! h
  have lt : max m c < a := max_lt h hc
  exact visible ((max m c+a)/2) (by linarith [le_max_left m c])
    (by linarith [le_max_right m c]) (by linarith)

/-- The positive energy vacuum pair cannot see a spacelike cut. -/
theorem vacuum {E p B : ℝ} (hc : p^2 ≤ E^2)
    (h : B^2 < p^2-E^2) : False := by nlinarith

#print axioms invariant_cost
#print axioms finite_cut
#print axioms oriented
#print axioms tail
#print axioms sum_timelike
#print axioms affine_null
#print axioms linear_residue
#print axioms normalized_tip
#print axioms slice_criterion
#print axioms vacuum
end SpacelikeTransfer
