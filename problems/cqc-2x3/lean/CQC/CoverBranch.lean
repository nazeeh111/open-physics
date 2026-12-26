import CQC.CoverLevel

/-! A level curve parameterized by the squared radius. The first component
is uniquely specified on a fixed interval, including both end radii. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

/-- A segment of squared radii and a range of first coordinates on which
the first partial derivative crosses one fixed value. -/
structure Strip (s t x a p : ℝ) : Prop where
  left : 0 < s
  right : t < 1
  step : s < t
  start : 0 < x
  finish : x < a
  square : 2*a^2 < s
  dep : 1/2 < depth s
  va : slope s a = p
  vx : slope t x = p

variable {s t x a p : ℝ}

theorem Strip.range (h : Strip s t x a p) :
    a < 1 ∧ axisCost a < H s :=
  below_one h.square.le (h.step.trans h.right) h.dep h.left

theorem Strip.steep (h : Strip s t x a p) {r : ℝ} (hr : r ∈ Icc s t) :
    H s ≤ H r ∧ StrictMonoOn (slope r) (Icc 0 a) := by
  have le : H s ≤ H r := by
    rcases hr.1.eq_or_lt with hr'|hr'
    · exact le_of_eq (congrArg H hr')
    exact (H_lt h.left hr' (hr.2.trans_lt h.right)).le
  exact ⟨le,growth h.range.1 (h.range.2.trans_le le)⟩

theorem Strip.select (h : Strip s t x a p) :
    ∃ u : ℝ → ℝ, ∀ r ∈ Icc s t, u r ∈ Icc x a ∧ slope r (u r) = p := by
  have ex (r : ℝ) : ∃ v : ℝ, r ∈ Icc s t → v ∈ Icc x a ∧ slope r v = p := by
    by_cases hr : r ∈ Icc s t
    · have le : H r ≤ H t := by
        rcases hr.2.eq_or_lt with hr'|hr'
        · exact le_of_eq (congrArg H hr')
        exact (H_lt (h.left.trans_le hr.1) hr' h.right).le
      have h1 : slope r x ≤ p := by
        rw [← h.vx,slope,slope]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left le h.start.le) _
      have h2 : p ≤ slope r a := by
        rw [← h.va,slope,slope]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left
          (h.steep hr).1 (h.start.trans h.finish).le) _
      have hc : ContinuousOn (slope r) (Icc x a) := by
        intro v hv
        have hd := hasDeriv_A (h.start.le.trans hv.1) (hv.2.trans_lt h.range.1)
        exact ((continuousAt_id.mul continuousAt_const).sub hd.continuousAt).continuousWithinAt
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc h.finish.le hc (show p ∈ Icc _ _ from ⟨h1,h2⟩)
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun e => (hr e).elim⟩
  choose u hu using ex
  exact ⟨u,hu⟩

variable {u : ℝ → ℝ}

def Level (s t x a p : ℝ) (u : ℝ → ℝ) :=
  ∀ r ∈ Icc s t, u r ∈ Icc x a ∧ slope r (u r) = p

theorem Strip.domain (h : Strip s t x a p) (hu : Level s t x a p u) {r : ℝ}
    (hr : r ∈ Icc s t) : u r ∈ Icc (0:ℝ) a :=
  ⟨h.start.le.trans (hu r hr).1.1,(hu r hr).1.2⟩

theorem Strip.radius (h : Strip s t x a p) (hu : Level s t x a p u) {r : ℝ}
    (hr : r ∈ Icc s t) : 0 < u r ∧ 2*(u r)^2 < r := by
  have hd := (hu r hr).1
  have e := h.start.trans_le hd.1
  exact ⟨e,by nlinarith only [h.square,hr.1,pow_le_pow_left₀ e.le hd.2 2]⟩

theorem Strip.ends (h : Strip s t x a p) (hu : Level s t x a p u) :
    u s = a ∧ u t = x := by
  have hs : s ∈ Icc s t := left_mem_Icc.mpr h.step.le
  have ht : t ∈ Icc s t := right_mem_Icc.mpr h.step.le
  exact ⟨(h.steep hs).2.injOn (h.domain hu hs) ⟨(h.start.trans h.finish).le,le_rfl⟩
      ((hu s hs).2.trans h.va.symm),
    (h.steep ht).2.injOn (h.domain hu ht) ⟨h.start.le,h.finish.le⟩
      ((hu t ht).2.trans h.vx.symm)⟩

theorem Strip.level_continuous (h : Strip s t x a p) (hu : Level s t x a p u) :
    ContinuousOn u (Icc s t) := by
  intro r hr
  have hd := (deriv_H (h.left.trans_le hr.1) (hr.2.trans_lt h.right)).continuousAt
  have d0 : 0 < H s-axisCost a := sub_pos.mpr h.range.2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun w => ‖-u r*(H w-H r)‖ / (H s-axisCost a)) (𝓝[Icc s t] r) (𝓝 0) := by
    have f : Tendsto (fun w => -u r * (H w - H r)) (𝓝[Icc s t] r) (𝓝 (-u r * (H r-H r))) :=
      (tendsto_const_nhds (x := -u r)).mul
        ((hd.tendsto.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := H r)))
    simpa using f.norm.div_const (H s-axisCost a)
  apply squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) _ ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  have le := dslope_cost h.range.1 (h.domain hu hr) (h.domain hu hw)
  have e := common_level ((hu r hr).2.trans (hu w hw).2.symm)
  rw [← e,norm_mul, le_div_iff₀ d0]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub (h.steep hw).1 le).trans (Real.le_norm_self _)) (norm_nonneg _)

end CQC.Cover.Support
