import CQC.LowerBarriers

/-! A finite test for arbitrary lower sets in the ordered bias sector.
The first condition detects when even the full list would fail. The
second condition gives the unique smallest successful selection. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
open CQC.Cover.Geometry CQC.Cover.Margin
set_option maxRecDepth 131072
set_option maxHeartbeats 6000000

theorem locate_below (ss : List Slice) (sub : ∀ s ∈ ss, s ∈ strips)
    {first stop : ℕ} (ok : check stop first ss = true)
    {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (safe : Admissible x z)
    (hl : Geometry.coord first < z) (hh : z ≤ Geometry.coord stop) :
    inRow x z := by
  induction ss generalizing first with
  | nil =>
    simp only [check,decide_eq_true_eq] at ok
    exact False.elim ((not_le.mpr hl) (hh.trans (coord_mono ok)))
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hs,sp⟩,rest⟩ := ok
    rcases le_or_gt z (Geometry.coord s.high) with t|t
    · have h₀ := sub s List.mem_cons_self
      have lb := (coord_mono hs).trans hl.le
      have hr := right_margin s h₀
      have he : 0 < Geometry.coord s.edge := by
        rcases hr with e|e
        · exact ((coord_nonnegative first).trans_lt hl).trans_le (t.trans (coord_mono e))
        exact lt_trans (by norm_num : (0:ℝ) < 1/200) e.1
      rcases le_or_gt x (Geometry.coord s.edge) with j|j
      · exact closed_span s.tiles (indexed_tiles s h₀) sp he hx j lb t
      have kn : s.edge < s.high :=
        lt_of_not_ge (fun k => (not_le.mpr j) (hz.trans (t.trans (coord_mono k))))
      have cert := List.all_eq_true.mp every_strip s h₀
      rw [detects,Bool.or_eq_true,decide_eq_true_eq] at cert
      obtain ⟨p,hp,w⟩ := List.any_eq_true.mp (cert.resolve_left (not_le.mpr kn))
      obtain ⟨a,b⟩ := of_decide_eq_true w
      rcases safe.2 p hp with u|v
      · exact False.elim ((not_le.mpr j) (u.trans (coord_mono a)))
      exact False.elim ((not_le.mpr hl) (v.trans (coord_mono (b.trans hs))))
    exact ih (fun r hr => sub r (List.mem_cons_of_mem _ hr)) rest t

theorem available {x z : ℝ} (hx : 0 ≤ x) (ho : x ≤ z)
    (safe : Admissible x z) : region (List.finRange 1753) x z := by
  rcases le_or_gt z (1/5) with h|h
  · exact .inl h
  have lo : Geometry.coord 20000000 < z := by norm_num [Geometry.coord]; linarith only [h]
  have hi : z ≤ Geometry.coord 99950000 := by norm_num [Geometry.coord]; linarith only [safe.1]
  obtain ⟨i,u,v⟩ := locate_below strips (fun _ hs => hs) endpoints_checked hx ho safe lo hi
  exact .inr ⟨i,List.mem_finRange i,u,v⟩

def Passes (K : Region) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x ≤ z → K x z → Admissible x z

theorem full_iff {K : Region} (down : Down K) :
    Feasible K ↔ Passes K :=
  ⟨fun f _ _ hx ho q => restriction down f hx ho q,
   fun h _ _ hx ho q => available hx ho (h _ _ hx ho q)⟩

theorem full_criterion {K : Region} (down : Down K) (s : List Address) :
    Covered K s ↔ Passes K ∧ minimum K ⊆ s.toFinset := by
  rw [least down,full_iff down]

theorem budget {K : Region} (down : Down K) (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧ Covered K s) ↔
      Passes K ∧ (minimum K).card ≤ n := by
  rw [cost down,full_iff down]

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.locate_below
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.available
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.full_iff
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.full_criterion
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.budget
