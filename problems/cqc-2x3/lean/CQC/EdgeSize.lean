import CQC.EdgeLower
import CQC.EdgeLog

/-! Bounds for the low moments and the reciprocal denominator. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem h_mono {s t : ℝ} (he : s ≤ t) (ht : t < 1) : h s ≤ h t := by
  refine integral_mono (compact_int (value_cont 2 0 (he.trans_lt ht)))
    (compact_int (value_cont 2 0 ht)) ?_
  intro q
  exact div_le_div_of_nonneg_left (pow_nonneg q.property.1 _) (pow_pos (den_positive ht q) _)
    (pow_le_pow_left₀ (den_positive ht q).le (sub_le_sub_left
      (mul_le_mul_of_nonneg_right he (sq_nonneg _)) _) _)

theorem h_small {t : ℝ} (ht : 0 ≤ t) (he : t ≤ 1/50) :
    1/3 ≤ h t ∧ h t ≤ 7/20 ∧ 0 ≤ h₁ t ∧ h₁ t ≤ 21/100 ∧ h₂ t ≤ 4/25 := by
  have ht' : t < 1 := by linarith
  have u := moment_upper 2 0 he (by norm_num) (by norm_num)
  have v := moment_upper 2 1 he (by norm_num) (by norm_num)
  have w := moment_upper 2 2 he (by norm_num) (by norm_num)
  have l := moment_lower 2 0 ht ht'
  have r := moment_lower 2 1 ht ht'
  unfold h h₁ h₂
  norm_num at u v w l r
  exact ⟨l,u.trans (by norm_num),le_trans (by norm_num) r,v.trans (by norm_num),w.trans (by norm_num)⟩

theorem h_cap {t : ℝ} (ht : t ≤ 1/1000) : h t ≤ 167/500 :=
  (moment_upper 2 0 ht (by norm_num) (by norm_num)).trans (by norm_num)

theorem full_pos {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hd : s+t < 1) :
    7/100 ≤ coef s t := by
  have hlo : 1/3 ≤ h s := by
    have u := moment_lower 2 0 hs.le (show s < 1 by linarith)
    norm_num at u
    exact u
  apply le_trans _ (coef_lower hs ht hd)
  unfold c
  linarith only [hlo]

theorem coef_edge {s t : ℝ} (hs : 49/50 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    71/50 ≤ coef s t ∧ 139/100 ≤ base s t := by
  have hs0 : 0 < s := by linarith
  have e := f98
  rw [f_decomp (by norm_num) (by norm_num)] at e
  have hk : 71/50 ≤ coef s t := by
    apply le_trans _ (coef_lower hs0 ht hd)
    rw [c]
    linarith only [h_mono hs (show s < 1 by linarith),e]
  refine ⟨hk,?_⟩
  rw [← coef_eq hs0]
  exact le_trans (by norm_num : (139:ℝ)/100 ≤ 49/50*(71/50))
    (mul_le_mul hs hk (by norm_num) hs0.le)

theorem coef_cap {s t : ℝ} (hs : 999/1000 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) :
    14/5 ≤ coef s t := by
  have e := f999
  rw [f_decomp (by norm_num) (by norm_num)] at e
  apply le_trans _ (coef_lower (by linarith) ht hd)
  rw [c]
  linarith only [h_mono hs (show s < 1 by linarith),e]

theorem av_low (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (he : t ≤ 1/50) :
    0 ≤ av n 0 t 0 1 ∧ av n 0 t 0 1 ≤
      (1/(((0+2*n : ℕ):ℝ)+1))/(1-1/50)^(n+1)*(1/((n:ℝ)+1)) := by
  have hd : 0+t < 1 := by linarith
  constructor
  · apply integral_nonneg
    intro θ
    have g := (arg_up (s := 0) ht θ).trans_lt hd
    exact mul_nonneg (integral_nonneg (value_nonneg 0 n g))
      (pow_nonneg (arg_down zero_le_one θ) _)
  rw [← unit_power n,← integral_const_mul]
  apply integral_mono (term_int n le_rfl ht hd 0 1)
    (compact_int (continuous_const.mul (continuous_subtype_val.pow _)))
  intro θ
  have h1 : arg 0 t θ ≤ 1/50 := (arg_up ht θ).trans (by simpa using he)
  have h2 : arg 0 1 θ = θ.val := by simp [arg]
  rw [term,h2]
  exact mul_le_mul_of_nonneg_right (moment_upper 0 n h1 (by norm_num) (by norm_num))
    (pow_nonneg θ.property.1 _)

theorem low_angles {t : ℝ} (ht : 0 ≤ t) (he : t ≤ 1/50) :
    0 ≤ av 1 0 t 0 1 ∧ av 1 0 t 0 1 ≤ 1/5 ∧ av 2 0 t 0 1 ≤ 1/10 :=
  ⟨(av_low 1 ht he).1,(av_low 1 ht he).2.trans (by norm_num),
    (av_low 2 ht he).2.trans (by norm_num)⟩

end CQC.Cover.Edge
