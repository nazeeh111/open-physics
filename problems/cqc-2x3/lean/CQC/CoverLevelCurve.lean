import CQC.CoverBranch

/-! Implicit derivative at fixed first slope, with no choice of a global inverse function. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

variable {s t x a p : ℝ} {u : ℝ → ℝ}

def speed (u : ℝ → ℝ) (r : ℝ) := -u r * rate r / (H r-axisCost (u r))

theorem Strip.speed_at (h : Strip s t x a p) (hu : Level s t x a p u)
    {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt u (speed u r) r ∧ speed u r < 0 := by
  have hi : r ∈ Icc s t := Ioo_subset_Icc_self hr
  have hx := h.domain hu hi
  have hr0 := h.left.trans hr.1
  have hr1 := hr.2.trans h.right
  have hm : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hlo : 0 < H r - axisCost (u r) :=
    sub_pos.mpr ((axis_mono hx.1 hx.2 h.range.1).trans_lt
      (h.range.2.trans_le (h.steep hi).1))
  have hd := hasDeriv_A hx.1 (hx.2.trans_lt h.range.1)
  have hc : ContinuousAt (dslope A (u r)) (u r) :=
    continuousAt_dslope_same.mpr hd.differentiableAt
  have hcc : ContinuousAt (fun w => dslope A (u r) (u w)) r :=
    hc.comp (h.level_continuous hu |>.continuousAt hm)
  have hdn : Tendsto (fun w => H w - dslope A (u r) (u w)) (𝓝[≠] r)
      (𝓝 (H r - axisCost (u r))) := by
    have q := ((deriv_H hr0 hr1).continuousAt.tendsto.sub hcc.tendsto)
    rw [dslope_same,hd.deriv] at q
    exact tendsto_nhdsWithin_of_tendsto_nhds q
  constructor
  · rw [hasDerivAt_iff_tendsto_slope]
    have g := ((hasDerivAt_iff_tendsto_slope.mp (deriv_H hr0 hr1)).const_mul
      (-u r)).div hdn hlo.ne'
    refine g.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with w hw
    have hn : 0 < H w - dslope A (u r) (u w) := sub_pos.mpr
      ((dslope_cost h.range.1 hx (h.domain hu hw)).trans_lt
        (h.range.2.trans_le (h.steep hw).1))
    have id := common_level ((hu r hi).2.trans (hu w hw).2.symm)
    simp only [Pi.div_apply,slope_def_field]
    rw [div_eq_iff hn.ne']
    calc
      _ = (-u r*(H w-H r))/(w-r) := (mul_div_assoc _ _ _).symm
      _ = _ := by rw [← id];ring
  · exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (h.radius hu hi).1) (rate_pos hr0 hr1)) hlo

def other (u : ℝ → ℝ) (r : ℝ) := Real.sqrt (r-(u r)^2)
def otherSpeed (u : ℝ → ℝ) (r : ℝ) :=
  (1-2*u r * speed u r)/(2*other u r)

theorem Strip.other_pos (h : Strip s t x a p) (hu : Level s t x a p u)
    {r : ℝ} (hr : r ∈ Icc s t) :
    0 < other u r ∧ other u r < 1 ∧ (u r)^2+(other u r)^2 = r := by
  have hh := (h.radius hu hr).2
  have hk : 0 < r-u r^2 := by linarith only [hh,sq_nonneg (u r)]
  have e : other u r ^ 2 = r - (u r)^2 := Real.sq_sqrt hk.le
  exact ⟨Real.sqrt_pos.2 hk,by nlinarith only [e,hr.2,h.right,sq_nonneg (u r)],by rw [e];ring⟩

theorem Strip.other_at (h : Strip s t x a p) (hu : Level s t x a p u)
    {r : ℝ} (hr : r ∈ Ioo s t) :
    HasDerivAt (other u) (otherSpeed u r) r ∧
    0 < otherSpeed u r ∧
    2 * (u r * speed u r + other u r * otherSpeed u r) = 1 := by
  have hi := Ioo_subset_Icc_self hr
  obtain ⟨hd,hn⟩ := h.speed_at hu hr
  obtain ⟨hp,hl⟩ := h.radius hu hi
  have ho := (h.other_pos hu hi).1
  have hv : 0 < r-(u r)^2 := by linarith [sq_nonneg (u r)]
  refine ⟨?_,?_,?_⟩
  · have a := ((hasDerivAt_id' r).sub (hd.pow 2)).sqrt hv.ne'
    simpa [other,otherSpeed] using a
  · have hneg := mul_neg_of_pos_of_neg (show 0 < 2 * u r by positivity) hn
    exact div_pos (by linarith) (by positivity)
  · unfold otherSpeed
    field_simp
    ring

theorem Strip.other_continuous (h : Strip s t x a p) (hu : Level s t x a p u) :
    ContinuousOn (other u) (Icc s t) :=
  (continuousOn_id.sub ((h.level_continuous hu).pow 2)).sqrt

end CQC.Cover.Support
