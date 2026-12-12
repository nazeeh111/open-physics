import Cloning.Cubic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A spectral-theorem-free verification of the mixed resolvent estimate
and of the final four-vector quadratic-form bound. -/
namespace Cloning

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (M : E →ₗ[ℝ] E)

def Jform (s : ℝ) (x : E) :=
  (s^2 - 3) * ‖x‖^2 + s * ⟪x,M x⟫ + ‖M x‖^2

variable (s : ℝ) (root : Root s)
  (sym : ∀ x y : E, ⟪M x,y⟫ = ⟪x,M y⟫)
  (cap : ∀ x : E, ‖M x‖ ≤ 2 * ‖x‖)

include cap in
lemma limits (x : E) : -2*‖x‖^2 ≤ ⟪x,M x⟫ ∧ ⟪x,M x⟫ ≤ 2*‖x‖^2 := by
  have hh := mul_le_mul_of_nonneg_left (cap x) (norm_nonneg x)
  have hb := real_inner_le_norm x (-M x)
  rw [inner_neg_right, norm_neg] at hb
  constructor <;> linarith only [hh,hb,real_inner_le_norm x (M x)]

include cap root in
theorem Jform_floor (x : E) : (s-1)^2*‖x‖^2 ≤ Jform M s x := by
  have ht := mul_nonneg (show 0 ≤ s-4 by linarith [root.lo])
    (show 0 ≤ ⟪x,M x⟫+2*‖x‖^2 by linarith [(limits M cap x).1])
  have hr := sq_nonneg ‖(2:ℝ) • x + M x‖
  rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg (by norm_num)] at hr
  unfold Jform
  linarith only [ht,hr]

lemma Jform_parallelogram (a b : E) :
    4 * Jform M s ((2:ℝ)⁻¹ • (a+b)) =
    2 * Jform M s a + 2 * Jform M s b - Jform M s (a-b) := by
  simp only [Jform, ← real_inner_self_eq_norm_sq, map_add, map_sub, map_smul,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  ring

include root sym cap in
theorem resolvent_form (z : E) :
    denom s * ⟪s • z - M z,z⟫ ≤ Jform M s (s • z - M z) := by
  let y := z + M z
  have hp : 0 ≤ ‖(2:ℝ) • y - M y‖^2 +
      (s-2) * (2*‖y‖^2 - ⟪y,M y⟫) := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith [root.lo])
      (sub_nonneg.mpr (limits M cap y).2))
  have he : Jform M s (s • z - M z) - denom s * ⟪s • z - M z,z⟫ =
      ‖(2:ℝ) • y - M y‖^2 + (s-2) * (2*‖y‖^2 - ⟪y,M y⟫) := by
    simp only [Jform, denom, y, ← real_inner_self_eq_norm_sq, map_add, map_sub, map_smul,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, sym]
    ring
  exact sub_nonneg.mp (he.symm ▸ hp)

include cap root in
theorem resolvent_exists [FiniteDimensional ℝ E] (H : E) :
    ∃ z : E, s • z - M z = H := by
  let L := s • (LinearMap.id : E →ₗ[ℝ] E) - M
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    change s • x - M x = 0 at hx
    have h := cap x
    rw [← sub_eq_zero.mp hx, norm_smul, Real.norm_of_nonneg (by linarith [root.lo])] at h
    by_contra he
    have hp := mul_pos (show 0 < s-2 by linarith [root.lo]) (norm_pos_iff.mpr he)
    linarith
  exact (LinearMap.injective_iff_surjective.mp inj) H

include root sym cap in
lemma completeSquare (z w : E) :
    8 * ⟪s • z - M z,w⟫ + ⟪w,M w⟫ ≤ s*‖w‖^2 + 16 * ⟪s • z - M z,z⟫ := by
  let d := w - (4:ℝ) • z
  have h : ⟪d,M d⟫ ≤ s*‖d‖^2 := le_trans (limits M cap d).2
    (mul_le_mul_of_nonneg_right (by linarith [root.lo]) (sq_nonneg _))
  have hw := sym z w
  simp only [d, ← real_inner_self_eq_norm_sq, map_sub, map_smul,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_comm z w, real_inner_comm (M z) w, real_inner_comm (M w) z,
    real_inner_comm (M z) z] at h ⊢
  rw [real_inner_comm (M w) z] at hw
  linarith only [hw,h]

include root sym cap in
/-- In the cloning application A, B are the two pairs of endpoint
contractions, g is the endpoint distance squared and T is the trace sum.
The hypotheses isolate precisely which operator estimates this theorem uses. -/
theorem mixedUpper [FiniteDimensional ℝ E] (A B w : E) (n g T : ℝ)
    (hg : 0 ≤ g) (hn : ‖A‖^2 + ‖B‖^2 ≤ 2*n)
    (h1 : ⟪A,M A⟫ + ⟪B,M B⟫ ≤ ‖A‖^2 + ‖B‖^2)
    (h2 : ‖M A‖^2 + ‖M B‖^2 ≤ 5*(‖A‖^2 + ‖B‖^2) - 2*T)
    (hT : 2*n - T ≤ 16*(2*n - (‖A‖^2 + ‖B‖^2)) + 4*‖A-B‖^2 + 7*g) :
    n - g + 8 * ⟪(2:ℝ)⁻¹ • (A+B),w⟫ + ⟪w,M w⟫ ≤ s*(n+‖w‖^2) := by
  let H := (2:ℝ)⁻¹ • (A+B)
  obtain ⟨z,hz⟩ := resolvent_exists M s root cap H
  have hres := resolvent_form M s root sym cap z
  rw [hz] at hres
  have hcom := completeSquare M s root sym cap z w
  rw [hz] at hcom
  have hj : Jform M s H ≤ (s^2+s+2)*(n-(2*n-(‖A‖^2+‖B‖^2))/2)
      - T - (s-1)^2*‖A-B‖^2/4 := by
    have hsum : Jform M s A + Jform M s B ≤ (s^2+s+2)*(‖A‖^2+‖B‖^2) - 2*T := by
      unfold Jform
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ s by linarith [root.lo]), h2]
    dsimp [H]
    linarith only [Jform_parallelogram M s A B,Jform_floor M s root cap (A-B),hsum]
  have hu := root.assemble (sub_nonneg.mpr hn) (sq_nonneg _) hg hT hj hres
  change n - g + 8 * ⟪H,w⟫ + ⟪w,M w⟫ ≤ _
  linarith only [hu,hcom]

end
end Cloning
