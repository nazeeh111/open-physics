import Cloning.Bounds

/-! # Private records in two-copy cloning

A sequential disturbance estimate over real Hilbert spaces (the complex
case uses the real part), the two orders of the transfer equation, and
the scalar obstruction in the two-flag example. -/

namespace Cloning.Records
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A continuation operator. The spectral hypotheses are those of a
self-adjoint operator with spectrum in [0,1]. -/
structure Step (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  C : E →ₗ[ℝ] E
  symm : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫
  pos : ∀ x, 0 ≤ ⟪x, x - C x⟫
  sq : ∀ x, ‖C x‖^2 ≤ ⟪x, C x⟫

/-- Pay for one step with the disturbance on the original vector
and one quarter of the squared norm lost by the current vector. -/
theorem charge (P : Step E) (x y : E) :
    ⟪x, y - P.C y⟫ ≤ ⟪x, x - P.C x⟫ + (‖y‖^2 - ‖P.C y‖^2)/4 := by
  have h := P.pos ((2 : ℝ) • x - y)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at h
  have he : ⟪y, P.C x⟫ = ⟪x, P.C y⟫ := by
    rw [real_inner_comm, P.symm]
  rw [he, show ⟪y,x⟫ = ⟪x,y⟫ from real_inner_comm _ _, real_inner_self_eq_norm_sq y] at h
  simp only [inner_sub_right]
  linarith only [h, P.sq y]

def run : List (Step E) → E → E
  | [], y => y
  | P :: rest, y => run rest (P.C y)

def cost : List (Step E) → E → ℝ
  | [], _ => 0
  | P :: rest, x => ⟪x,x - P.C x⟫ + cost rest x

/-- The steps are used in list order and need not commute. -/
theorem telescope (steps : List (Step E)) (x y : E) :
    ⟪x, y - run steps y⟫ ≤ cost steps x + (‖y‖^2 - ‖run steps y‖^2)/4 := by
  induction steps generalizing y with
  | nil => simp [run, cost]
  | cons P steps ih =>
    have d := ih (P.C y)
    have c := charge P x y
    simp only [run, cost, inner_sub_right] at c d ⊢
    linarith only [c, d]

/-- The squared distance to the unchanged continuation slot is the
left hand side when the full measurement is isometric. -/
theorem gentle (steps : List (Step E)) (x : E) :
    2 * ⟪x, x - run steps x⟫ ≤ 4 * cost steps x := by
  have h := telescope steps x x
  have z := sq_nonneg ‖x - run steps x‖
  rw [norm_sub_sq_real] at z
  simp only [inner_sub_right, real_inner_self_eq_norm_sq] at h ⊢
  linarith only [h, z]

/-- Expansion of the two orientations after Schmidt decomposition. -/
theorem transfer (a b : E) (p q : ℝ) :
    ‖p • a - q • b‖^2 + ‖q • a - p • b‖^2 =
    (p-q)^2 * (‖a‖^2+‖b‖^2) + 2*p*q*‖a-b‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem transferWeights (a b : E) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p-q)^2 * (‖a‖^2+‖b‖^2) ≤
    ‖p • a - q • b‖^2 + ‖q • a - p • b‖^2 := by
  rw [transfer]
  exact le_add_of_nonneg_right (by positivity)

/-- When the ratio is at least two the smaller squared coefficient
can be charged to the discrepancy without a ratio-dependent loss. -/
theorem distant (a b : E) (p q : ℝ) (hp : 0 ≤ p) (h : 2*p ≤ q) :
    p^2 * (‖a‖^2+‖b‖^2) ≤
    ‖p • a - q • b‖^2 + ‖q • a - p • b‖^2 := by
  have hq : 0 ≤ q := by linarith
  apply le_trans _ (transferWeights a b p q hp hq)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [mul_nonneg hq (sub_nonneg.mpr h)]

/-- A least-squares lower bound on any scalar applied privately to
the two coordinates. No hypothesis on the scalar is used. -/
theorem flagError (a b d o z : ℝ) :
    (a*o-b*d)^2 ≤ (a^2+b^2) * ((z*a-d)^2 + (z*b-o)^2) := by
  linear_combination sq_nonneg (a*(z*a-d)+b*(z*b-o))

theorem flagGap (r t p q : ℝ) :
    ((r+t)/2) * ((r*p-t*q)/2) - ((r-t)/2) * ((r*p+t*q)/2) =
    r*t*(p-q)/2 := by ring

theorem flagCost (r t p q z : ℝ) :
    (r*t*(p-q)/2)^2 ≤ (r^2+t^2)/2 *
      ((z*((r+t)/2)-(r*p+t*q)/2)^2 + (z*((r-t)/2)-(r*p-t*q)/2)^2) := by
  rw [← flagGap, show (r^2+t^2)/2 = ((r+t)/2)^2 + ((r-t)/2)^2 by ring]
  exact flagError _ _ _ _ _

end
end Cloning.Records
