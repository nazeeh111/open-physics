import CQC.CoverLevelCurve

/-! Strict growth of the second partial derivative along any fixed first slope. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

variable {s t x a p : ℝ} {u : ℝ → ℝ}

def secondSlope (u : ℝ → ℝ) (r : ℝ) := slope r (other u r)

theorem Strip.positive_derivative (h : Strip s t x a p) (hu : Level s t x a p u)
    {r : ℝ} (hr : r ∈ Ioo s t) : 0 < deriv (secondSlope u) r := by
  have hi := Ioo_subset_Icc_self hr
  have hr0 := h.left.trans hr.1
  have hr1 := hr.2.trans h.right
  obtain ⟨hv,hv1,hv2⟩ := h.other_pos hu hi
  obtain ⟨hd,hpos,eq⟩ := h.other_at hu hr
  have hy : HasDerivAt (secondSlope u)
      (otherSpeed u r * H r + other u r * rate r -
         axisCost (other u r) * otherSpeed u r) r :=
    (hd.mul (deriv_H hr0 hr1)).sub ((hasDeriv_A hv.le hv1).comp r hd)
  rw [hy.deriv]
  have ha := h.domain hu hi
  have h₀ : 0 < H r-axisCost (u r) :=
    sub_pos.mpr ((axis_mono ha.1 ha.2 h.range.1).trans_lt
      (h.range.2.trans_le (h.steep hi).1))
  have he : speed u r * (H r - axisCost (u r)) = -u r * rate r :=
    div_mul_cancel₀ _ h₀.ne'
  have hg := h.dep.trans_le (depth_mono h.left hi.1 hr1)
  have hq : 0 < form (u r) (other u r) (speed u r) (otherSpeed u r) := by
    have hpos' := (h.radius hu hi).1
    have f := strong_form (show 0 < (u r)^2 + (other u r)^2 by rw [hv2];exact hr0)
      (by rw [hv2];exact hr1) (by rw [hv2];exact hg.le) (speed u r) (otherSpeed u r)
    rw [hv2] at f
    exact lt_of_lt_of_le (mul_pos (by linarith only [hg]) (by positivity)) f
  unfold form at hq
  rw [hv2] at hq
  apply pos_of_mul_pos_left _ hpos.le
  linarith only [hq, congrArg (fun v => v * speed u r) he,
    congrArg (fun v => v * (u r*speed u r+other u r*otherSpeed u r)*rate r) eq]

theorem Strip.rises (h : Strip s t x a p) (hu : Level s t x a p u) :
    secondSlope u s < secondSlope u t := by
  have hc : ContinuousOn (secondSlope u) (Icc s t) := by
    intro r hr
    have hr' := (deriv_H (h.left.trans_le hr.1) (hr.2.trans_lt h.right)).continuousAt
    have v := h.other_continuous hu r hr
    obtain ⟨hb,hb',_⟩ := h.other_pos hu hr
    exact (v.mul hr'.continuousWithinAt).sub
      ((hasDeriv_A hb.le hb').continuousAt.comp_continuousWithinAt v)
  have he := strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by
    rw [interior_Icc]
    exact fun _ hr => h.positive_derivative hu hr)
  exact he (left_mem_Icc.mpr h.step.le) (right_mem_Icc.mpr h.step.le) h.step

end CQC.Cover.Support
