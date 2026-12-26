import CQC.CoverHessian
import Mathlib.Analysis.Calculus.DSlope

/-! Derivative estimates for the level curves of the first component of the gradient. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

theorem below_one {a s : ℝ} (hs : 2*a^2 ≤ s) (h1 : s < 1)
    (hh : 1/2 < depth s) (hs0 : 0 < s) :
    a < 1 ∧ axisCost a < H s := by
  have h : 0 < 1-a^2 := by linarith only [hs,h1]
  have hx : a < 1 := by nlinarith
  refine ⟨hx,(div_lt_iff₀ h).mpr ?_⟩
  conv_lhs => rw [← depth_id hs0 h1]
  have h' : a^2 < s * depth s := by nlinarith only [hs,mul_lt_mul_of_pos_left hh hs0]
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left h' 1) (H_pos hs0 h1)).trans_eq (mul_comm _ _)

theorem axis_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    axisCost u ≤ axisCost v := by
  have hv' := hu.trans huv
  exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)

theorem growth {s v : ℝ} (hv : v < 1) (hb : axisCost v < H s) :
    StrictMonoOn (slope s) (Icc 0 v) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) v) :
      HasDerivAt (slope s) (H s-axisCost t) t := by
    simpa only [slope,axisCost,one_mul] using
      (((hasDerivAt_id' t).mul_const (H s)).sub (hasDeriv_A ht.1 (ht.2.trans_lt hv)))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : x ∈ Icc (0:ℝ) v := interior_subset hx
  rw [(hd x h).deriv]
  exact sub_pos.mpr ((axis_mono h.1 h.2 hv).trans_lt hb)

theorem dslope_cost {a u v : ℝ} (ha : a < 1) (hu : u ∈ Icc (0:ℝ) a)
    (hv : v ∈ Icc (0:ℝ) a) :
    dslope A u v ≤ axisCost a := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) a) :
      HasDerivAt A (axisCost t) t := hasDeriv_A ht.1 (ht.2.trans_lt ha)
  have mono (x y : ℝ) (h : x < y) (h0 : 0 ≤ x) (h1 : y ≤ a) :
      (A y-A x)/(y-x) ≤ axisCost a := by
    have sub : Icc x y ⊆ Icc 0 a := Icc_subset_Icc h0 h1
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope A axisCost h
      (fun t ht => (hd t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (sub (Ioo_subset_Icc_self ht)))
    rw [← e]
    exact axis_mono (h0.trans hc.1.le) (hc.2.le.trans h1) ha
  rcases lt_trichotomy u v with h|h|h
  · rw [dslope_of_ne _ h.ne',slope_def_field]
    exact mono u v h hu.1 hv.2
  · subst v
    rw [dslope_same,(hd u hu).deriv]
    exact axis_mono hu.1 hu.2 ha
  · rw [dslope_of_ne _ h.ne,slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub]
    exact mono v u h hv.1 hu.2

theorem common_level {s t u v : ℝ} (h : slope s u = slope t v) :
    (v-u)*(H t - dslope A u v) = -u*(H t-H s) := by
  have he : (v-u)*dslope A u v = A v - A u := by
    by_cases e : v = u
    · simp [e]
    rw [dslope_of_ne _ e,slope_def_field,mul_div_cancel₀ _ (sub_ne_zero.mpr e)]
  unfold slope at h
  linarith only [he,h]

end CQC.Cover.Support
