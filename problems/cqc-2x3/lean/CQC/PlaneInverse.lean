import CQC.HiddenSupport
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-! Real-variable tools for the ordered stationary equations. We take
the inverse only on the interval of squared radii between zero and one.
The last-crossing argument does not assume finitely many critical points. -/
noncomputable section
namespace CQC.Cover.Plane
open Set Filter Topology CQC.Hidden

def radiusOf := Function.invFunOn f (Ioo (0:ℝ) 1)

theorem strict_f : StrictMonoOn f (Ioo 0 1) := by
  intro s hs t ht h
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f fp h
    (fun r hr => (cont_f (hs.1.le.trans hr.1) (hr.2.trans_lt ht.2)).continuousWithinAt)
    (fun r hr => deriv_f (hs.1.trans hr.1) (hr.2.trans ht.2))
  have hp := fp_pos (hs.1.trans hu.1) (hu.2.trans ht.2)
  rw [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul] at hp
  exact sub_pos.mp hp

theorem recover_radius {s : ℝ} (hs : 0 < s) (ht : s < 1) : radiusOf (f s) = s :=
  strict_f.injOn.leftInvOn_invFunOn ⟨hs,ht⟩

theorem inverse_sample {s t q : ℝ} (hs : 0 < s) (ht : t < 1)
    (hst : s ≤ t) (hx : f s ≤ q) (hy : q ≤ f t) :
    s ≤ radiusOf q ∧ radiusOf q ≤ t ∧ f (radiusOf q) = q := by
  obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc hst
    (show ContinuousOn f (Icc s t) from fun _ h =>
      (cont_f (hs.le.trans h.1) (h.2.trans_lt ht)).continuousWithinAt)
    (show q ∈ Icc (f s) (f t) from ⟨hx,hy⟩)
  rw [recover_radius (hs.trans_le hr.1) (hr.2.trans_lt ht)]
  exact ⟨hr.1,hr.2,rfl⟩

theorem inverse_deriv {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    HasDerivAt radiusOf (fp s)⁻¹ (f s) := by
  let I := Ioo (0:ℝ) 1
  have inv (x : ℝ) (h : x ∈ I) := recover_radius h.1 h.2
  have mono : StrictMonoOn radiusOf (f '' I) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [inv x hx,inv y hy]
    exact (strict_f.lt_iff_lt hx hy).mp h
  have hi : f '' I ∈ 𝓝 (f s) := by
    obtain ⟨a,ha,ha'⟩ := exists_between hs
    obtain ⟨b,hb,hb'⟩ := exists_between ht
    have ha1 : a ∈ I := ⟨ha,ha'.trans ht⟩
    have hb1 : b ∈ I := ⟨hs.trans hb,hb'⟩
    have hs1 : s ∈ I := ⟨hs,ht⟩
    refine mem_of_superset (Icc_mem_nhds (strict_f ha1 hs1 ha') (strict_f hs1 hb1 hb)) ?_
    intro y hy
    obtain ⟨l,u,e⟩ := inverse_sample ha hb' (ha'.trans hb).le hy.1 hy.2
    exact ⟨radiusOf y,⟨ha.trans_le l,u.trans_lt hb'⟩,e⟩
  have hc : ContinuousAt radiusOf (f s) := by
    refine mono.continuousAt_of_image_mem_nhds hi ?_
    rw [recover_radius hs ht]
    exact mem_of_superset (Ioo_mem_nhds hs ht)
      (fun x hx => ⟨f x,⟨x,hx,rfl⟩,inv x hx⟩)
  refine HasDerivAt.of_local_left_inverse (f := f) hc ?_ (fp_pos hs ht).ne' ?_
  · rw [recover_radius hs ht]
    exact deriv_f hs ht
  · filter_upwards [hi] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [inv x hx]

theorem descent {a b p : ℝ} {q : ℝ → ℝ} (hab : a < b) (hb : p < q b)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt q d t ∧ (p < q t → d < 0)) :
    q b < q a := by
  have hf : ContinuousOn q (Icc a b) := fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  have last : ∃ r, a ≤ r ∧ r < b ∧ (r = a ∨ q r ≤ p) ∧ ∀ t ∈ Ioo r b, p < q t := by
    let D := {t ∈ Icc a b | q t ≤ p}
    by_cases hn : D.Nonempty
    · have hc : IsCompact D := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.isClosed_le hf (continuousOn_const (c := p))) (fun _ h => h.1)
      obtain ⟨r,hr,hg⟩ := hc.exists_isMaxOn hn continuousOn_id
      have hrb : r < b := hr.1.2.lt_of_ne (by
        intro h; exact (not_le.mpr hb) (h ▸ hr.2))
      refine ⟨r,hr.1.1,hrb,.inr hr.2,?_⟩
      intro t ht
      apply lt_of_not_ge
      intro h
      exact (not_le.mpr ht.1) (hg (show t ∈ D from ⟨⟨hr.1.1.trans ht.1.le,ht.2.le⟩,h⟩))
    refine ⟨a,le_rfl,hab,.inl rfl,?_⟩
    intro t ht
    apply lt_of_not_ge
    intro h
    exact hn ⟨t,⟨ht.1.le,ht.2.le⟩,h⟩
  obtain ⟨r,hr,hb',he,hq⟩ := last
  have sub : Icc r b ⊆ Icc a b := Icc_subset_Icc hr le_rfl
  obtain ⟨t,ht,h⟩ := exists_deriv_eq_slope q hb' (hf.mono sub)
    (fun u hu => (hd u (sub (Ioo_subset_Icc_self hu))).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd',hn⟩ := hd t (sub (Ioo_subset_Icc_self ht))
  have hn' := hn (hq t ht)
  rw [← hd'.deriv,h,div_lt_iff₀ (sub_pos.mpr hb')] at hn'
  rcases he with he|he
  · subst r
    linarith only [hn']
  linarith only [hn',he,hb]

end CQC.Cover.Plane
