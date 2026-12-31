import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two projections of a martingale increment. The additive budget is
a covariance error, paid once per crossing, without a lower bound
on a conditional probability or on a nonzero variance. -/

noncomputable section
open scoped InnerProductSpace
namespace YangMills.Angle

theorem square (a b c d t E u err : ℝ) (pos : 0 < E)
    (ab : a^2 + b^2 = E) (cd : c^2 + d^2 = E)
    (low : a*d*(a*d-b*c) ≤ E*u) (cap : u ≤ t*a*d + err) :
    (1-t^2)*a^2 ≤ (c+t*b)^2+2*err ∧
    (1-t^2)*d^2 ≤ (b+t*c)^2+2*err := by
  have id : 2*a*d*(a*d-b*c)-2*t*a*d*E -
      E*((1-t^2)*a^2-(c+t*b)^2) - (a*d-b*c-t*E)^2 = 0 := by
    linear_combination a^2*cd + (t^2*E-c^2)*ab
  have h : (1-t^2)*a^2 ≤ (c+t*b)^2+2*err := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [id,low,mul_le_mul_of_nonneg_left cap pos.le,
      sq_nonneg (a*d-b*c-t*E)]
  have eq : (1-t^2)*a^2-(c+t*b)^2 = (1-t^2)*d^2-(b+t*c)^2 := by
    linear_combination (1-t^2)*ab - (1-t^2)*cd
  exact ⟨h,by linarith only [eq,h]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cross (z x : H) := ‖z‖^2 • x - ‖x‖^2 • z

theorem length (z x : H) (hx : ⟪x,z⟫_ℝ = ‖x‖^2) :
    ‖cross z x‖ = ‖z‖ * ‖x‖ * ‖z-x‖ := by
  have sq : ‖cross z x‖^2 = (‖z‖ * ‖x‖ * ‖z-x‖)^2 := by
    rw [← real_inner_self_eq_norm_sq (cross z x),mul_pow,mul_pow,
      norm_sub_sq_real,real_inner_comm x z,hx]
    unfold cross
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm x z,hx]
    simp only [real_inner_self_eq_norm_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp sq

theorem gram (z x y : H) (pos : 0 < ‖z‖^2) (hx : ⟪x,z⟫_ℝ = ‖x‖^2)
    (hy : ⟪y,z⟫_ℝ = ‖y‖^2) :
    ‖x‖*‖y‖*(‖x‖*‖y‖ - ‖z-x‖*‖z-y‖) ≤ ‖z‖^2*⟪x,y⟫_ℝ := by
  have bound := (abs_le.mp (abs_real_inner_le_norm (cross z x) (cross z y))).1
  rw [length z x hx,length z y hy] at bound
  unfold cross at bound
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hx,real_inner_comm y z,hy,real_inner_self_eq_norm_sq] at bound
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound]

theorem projections (z x y : H) (t err : ℝ) (herr : 0 ≤ err)
    (hx : ⟪x,z⟫_ℝ = ‖x‖^2) (hy : ⟪y,z⟫_ℝ = ‖y‖^2)
    (cap : ⟪x,y⟫_ℝ ≤ t*‖x‖*‖y‖ + err) :
    (1-t^2)*‖x‖^2 ≤ (‖z-y‖+t*‖z-x‖)^2+2*err ∧
    (1-t^2)*‖y‖^2 ≤ (‖z-x‖+t*‖z-y‖)^2+2*err := by
  rcases eq_or_ne z 0 with h|h
  · subst z
    have xx : ‖x‖^2 = 0 := by simpa using hx.symm
    have yy : ‖y‖^2 = 0 := by simpa using hy.symm
    rw [xx, yy,mul_zero]
    constructor <;> positivity
  refine square _ _ _ _ _ (‖z‖^2) _ _ (by positivity) ?_ ?_
    (gram z x y (by positivity) hx hy) cap
  · rw [norm_sub_sq_real,real_inner_comm x z,hx]
    ring
  · rw [norm_sub_sq_real,real_inner_comm y z,hy]
    ring

/-- A strict regression allowance pays a quadratic error only once. -/
theorem excess (v u k z p : ℝ) (hv : 0 ≤ v) (hp : p < 1)
    (slack : 0 < p-(1-p)*k^2) (bound : v ≤ k*u+z) :
    (p-(1-p)*k^2) * (v^2-p*(u^2+v^2)) ≤ p*(1-p)*z^2 := by
  have h : v^2 ≤ (k*u+z)^2 := by nlinarith only [hv,bound]
  have h' := mul_le_mul_of_nonneg_left h
    (mul_nonneg slack.le (sub_nonneg.mpr hp.le))
  linarith only [h',sq_nonneg ((p-(1-p)*k^2)*u - (1-p)*k*z)]

#print axioms square
#print axioms gram
#print axioms projections
#print axioms excess
end YangMills.Angle

