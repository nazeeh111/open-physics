import CQC.CoverMarginData
import CQC.CoverRelative
import CQC.CoverFair

/-! Application to physical states. The four regional inputs below are
mathematical hypotheses. They distinguish the paper computations from
the geometric and boundary deductions verified here. -/

noncomputable section
namespace CQC.Cover.Application
open scoped ComplexOrder
open CQC.Entropy CQC.Cover.Geometry CQC.Cover.Physical CQC.Cover.Boundary
open CQC.Cover.Relative CQC.Cover.Margin

/-- A statement only about positive definite states with fixed, sorted
absolute qubit means. The first two equations use the measured tables. -/
def Regional (k x z : ℝ) : Prop :=
  ∀ (Q R : Setting) (M : Mat AB), paired Q R → Interior M →
    smallMean Q R M = x → largeMean Q R M = z →
    k * reserve Q R M ≤ Real.log 2 * defect Q R M

def target (x z : ℝ) : Prop := Regional (1/100000000000000) x z

/-- The reserves in the three regional comparisons are all at least
one part in 400 million times the sum with crossed weights. -/
structure Inputs : Prop where
  small : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z
  cap : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → Regional (1/500) x z
  boxes : ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 → Regional (1/400000000) x z) t
  plane : ∀ a b : ℝ, margin a b → ∀ x z : ℝ, a ≤ x → b ≤ z → x ≤ z →
    x^2+z^2 < 1 → target x z

theorem weaken {k x z : ℝ} (h : Regional k x z) (hk : 1/100000000000000 ≤ k) :
    target x z := by
  intro Q R M hp hm hx hz
  have hs : State M := ⟨hm.1.posSemidef,hm.2.1⟩
  exact (mul_le_mul_of_nonneg_right hk (reserve_nonnegative Q R hs)).trans (h Q R M hp hm hx hz)

theorem middle (h : Inputs) (ss : List Slice) (sub : ∀ s ∈ ss, s ∈ strips)
    {first stop : Nat} (ok : check stop first ss = true)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) (hd : x^2+z^2 < 1)
    (hl : coord first < z) (hh : z ≤ coord stop) : target x z := by
  induction ss generalizing first with
  | nil =>
    simp only [check, decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr hl) (hh.trans (coord_mono ok)))
  | cons s ss ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hs,sp⟩,rest⟩ := ok
    rcases le_or_gt z (coord s.high) with h1|h1
    · have h0 := sub s List.mem_cons_self
      have lb := (coord_mono hs).trans hl.le
      rcases le_or_gt x (coord s.edge) with e|e
      · have ix : coord 0 < x := by simpa [coord] using hx
        have step := span_sound s.tiles (h.boxes s h0) sp ix e lb h1
        exact weaken (step hx hz hd) (by norm_num)
      rcases right_margin s h0 with r|r
      · exact False.elim ((not_le.mpr e) (hz.trans (h1.trans (coord_mono r))))
      · exact h.plane _ _ r _ _ e.le lb hz hd
    · exact ih (fun r hr => sub r (List.mem_cons_of_mem _ hr)) rest h1

theorem interior_off_axis (h : Inputs) {x z : ℝ} (hx : 0 < x) (hz : x ≤ z)
    (hd : x^2+z^2 < 1) : target x z := by
  rcases le_or_gt z (1/5) with a|a
  · exact weaken (h.small _ _ hx.le hz a) (by norm_num)
  rcases le_or_gt (1999/2000) z with b|b
  · exact weaken (h.cap _ _ hx hz hd b) (by norm_num)
  apply middle h strips (fun _ hs => hs) endpoints_checked hx hz hd
  · norm_num [coord]
    linarith
  · norm_num [coord]
    linarith

theorem interior_from_regions (h : Inputs) (Q R : Setting) (hp : paired Q R)
    (M : Mat AB) (hm : Interior M) :
    (1/100000000000000:ℝ) * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have off (P T : Setting) (ht : paired P T) (hx : 0 < smallMean P T M) :
      (1/100000000000000:ℝ) * reserve P T M ≤ Real.log 2 * defect P T M :=
    interior_off_axis h hx (mean_order P T M).2 (mean_disk ht hm) P T M ht hm rfl rfl
  by_cases hq : mean (bornTable Q M) = 0
  · by_cases hr : mean (bornTable R M) = 0
    · have hz : largeMean Q R M ≤ 1/5 := by norm_num [largeMean,hq,hr]
      exact weaken (h.small _ _ (mean_order Q R M).1 (mean_order Q R M).2 hz)
        (by norm_num) Q R M hp hm rfl rfl
    · exact remove_fair ⟨hm.1.posSemidef,hm.2.1⟩ off hp (.inl ⟨hq,hr⟩)
  by_cases hr : mean (bornTable R M) = 0
  · exact remove_fair ⟨hm.1.posSemidef,hm.2.1⟩ off hp (.inr ⟨hr,hq⟩)
  exact off Q R hp (lt_min (abs_pos.mpr hq) (abs_pos.mpr hr))

theorem quantitative_from_regions (h : Inputs) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) :
    (1/100000000000000:ℝ) * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  quantitative_rank Q R _ (interior_from_regions h Q R hp) hs

theorem relative_from_regions (h : Inputs) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) :
    (rate Q R M / (1 + rate Q R M)) * quantum M ≤ defect Q R M :=
  relative_bound Q R hs (quantitative_from_regions h hp hs)

theorem inequality_from_regions (h : Inputs) {Q R : Setting} (hp : paired Q R)
    {M : Mat AB} (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have q := quantitative_from_regions h hp hs
  have r := reserve_nonnegative Q R hs
  have a : 0 ≤ Real.log 2 * defect Q R M := (mul_nonneg (by norm_num) r).trans q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (Real.log_pos (by norm_num : (1:ℝ) < 2)))

end CQC.Cover.Application
