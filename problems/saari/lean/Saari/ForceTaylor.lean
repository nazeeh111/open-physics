import Saari.Mechanics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# A uniform remainder estimate for Newton's inverse-square acceleration

The comparison vector has norm at least one. Only real Euclidean inner
products enter the proof. The approximation is affine in the displacement,
so averaging about two centers of mass removes its linear part exactly.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Cloud

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector points toward the source. At zero this is zero by convention. -/
def pull (x : E) : E := (1 / ‖x‖ ^ 3 : ℝ) • x

lemma pull_neg (x : E) : pull (-x) = -pull x := by
  simp only [pull, norm_neg, smul_neg]

/-- The linear term in the expansion about y. -/
def linearPart (y : E) : E →ₗ[ℝ] E where
  toFun u := (1 / ‖y‖^3 : ℝ) • u - (3 * ⟪y,u⟫ / ‖y‖^5 : ℝ) • y
  map_add' u v := by
    rw [smul_add, inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' a u := by
    simp only [RingHom.id_apply, real_inner_smul_right, smul_sub, smul_smul]
    rw [mul_comm _ a, show 3 * (a * ⟪y,u⟫) / ‖y‖ ^ 5 =
        a * (3 * ⟪y,u⟫ / ‖y‖ ^ 5) by ring]

private lemma factor_bound {a : ℝ} (ha : 10/11 ≤ a) :
    0 ≤ 1/a ∧ 1/a ≤ 11/10 := by
  have hp : 0 < a := by linarith
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩

private lemma radial_bounds {r R d k : ℝ} (hR : 1 ≤ R)
    (hd : d ≤ 1/350) (ht : |r-R| ≤ d)
    (hk : 2*k = r^2 - R^2 - d^2) :
    |1/r^3 - 1/R^3| ≤ (33/10)*d ∧
    |1/r^3 - 1/R^3 + 3*k/R^5| * R ≤ (33/4)*d^2 := by
  have hr : 99/100 ≤ r := by linarith [(abs_le.mp ht).1]
  have hrp : 0 < r := by linarith
  have hRp : 0 < R := by linarith
  have hA := factor_bound (a := R^4) (by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hR 4])
  have hB := factor_bound (a := r*R^3) (by
    have hl : 99/100 * (1:ℝ)^3 ≤ r * R^3 := by gcongr
    linarith)
  have hC := factor_bound (a := r^2*R^2) (by
    have hl : (99/100:ℝ)^2 * 1^2 ≤ r^2 * R^2 := by gcongr
    linarith)
  have hD := factor_bound (a := r^3*R) (by
    have hl : (99/100:ℝ)^3 * 1 ≤ r^3 * R := by gcongr
    linarith)
  have hs : (r-R)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  constructor
  · let b := 1/(r*R^3) + 1/(r^2*R^2) + 1/(r^3*R)
    have hb : 0 ≤ b ∧ b ≤ 33/10 := by
      unfold b
      constructor <;> linarith
    have id : 1/r^3 - 1/R^3 = (R-r)*b := by
      unfold b
      field_simp
      ring
    rw [id, abs_mul, abs_of_nonneg hb.1, abs_sub_comm, mul_comm]
    exact mul_le_mul hb.2 ht (abs_nonneg _) (by norm_num)
  · let b := 3*(1/R^4) + 6*(1/(r*R^3)) + 4*(1/(r^2*R^2)) + 2*(1/(r^3*R))
    have hb : 0 ≤ b ∧ b ≤ 33/2 := by
      unfold b
      constructor <;> linarith
    have id : (1/r^3 - 1/R^3 + 3*k/R^5)*R =
        (r-R)^2*b/2 - 3*d^2*(1/R^4)/2 := by
      rw [show k = (r^2 - R^2 - d^2)/2 by linarith]
      unfold b
      field_simp
      ring
    have hh (v : ℝ) : |v| * R = |v*R| := by rw [abs_mul, abs_of_pos hRp]
    rw [hh, id]
    have hn := mul_nonneg (sq_nonneg (r-R)) hb.1
    have hu := mul_le_mul hs hb.2 hb.1 (sq_nonneg d)
    have hv := mul_le_mul_of_nonneg_left hA.2 (sq_nonneg d)
    have hw := mul_nonneg (sq_nonneg d) hA.1
    apply abs_le.mpr
    constructor
    · linear_combination (1/2)*hn + (3/2)*hv + (33/5)*(sq_nonneg d)
    · linear_combination (1/2)*hu + (3/2)*hw

/-- On a ball of radius 1/350, the departure from the affine model is at
most twelve times the square of the displacement. -/
theorem pull_taylor {x y : E} (hy : 1 ≤ ‖y‖) (hd : ‖x-y‖ ≤ 1/350) :
    ‖pull x - (pull y + linearPart y (x-y))‖ ≤ 12 * ‖x-y‖^2 := by
  let A := 1 / ‖x‖ ^ 3 - 1 / ‖y‖ ^ 3
  let B := A + 3 * ⟪y,x-y⟫ / ‖y‖ ^ 5
  have hk : 2 * ⟪y,x-y⟫ = ‖x‖^2 - ‖y‖^2 - ‖x-y‖^2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm,
      norm_sub_sq_real]
    ring
  have h := radial_bounds hy hd (abs_norm_sub_norm_le x y) hk
  have id : pull x - (pull y + linearPart y (x-y)) = A • (x-y) + B • y := by
    change _ - (_ + ((1 / ‖y‖ ^ 3 : ℝ) • (x-y) -
        (3 * ⟪y,x-y⟫ / ‖y‖ ^ 5 : ℝ) • y)) = _
    simp only [pull, B, A, add_smul, sub_smul, smul_sub]
    abel
  rw [id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ : |A| * ‖x-y‖ ≤ 33/10 * ‖x-y‖ * ‖x-y‖ :=
    mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
  have h₂ : |B| * ‖y‖ ≤ 33/4 * ‖x-y‖^2 := h.2
  linarith only [h₁,h₂,sq_nonneg ‖x-y‖]

end Saari.Cloud
