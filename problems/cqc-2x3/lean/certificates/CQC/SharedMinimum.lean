import CQC.AnchorPath
import CQC.LowerFamilies

/-! Count the distinct addresses required by several simultaneous tests.
A rectangle used for more than one bound is counted only once. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
open CQC.Cover.Geometry
set_option maxRecDepth 131072
set_option maxHeartbeats 600000000

noncomputable def usedBy (ps : List (ℕ × ℕ)) (i : Address) : Bool :=
  ps.any fun p => decide (left i < p.1 ∧ bottom i < p.2)

noncomputable def demand (ps : List (ℕ × ℕ)) : List Address :=
  (List.finRange 1753).filter (usedBy ps)

variable {ps : List (ℕ × ℕ)}

/-- The empty list is allowed. Both comparisons are strict even though
the resulting cover is closed. -/
theorem forced (legal : ∀ p ∈ ps, 0 < p.1 ∧ p.1 ≤ p.2) (i : Address) :
    i ∈ demand ps ↔ Forces (Anchor.Path.Below ps) i := by
  rw [demand,List.mem_filter,usedBy,List.any_eq_true]
  constructor
  · rintro ⟨_,p,hp,lt⟩
    obtain ⟨a,b⟩ := of_decide_eq_true lt
    refine ⟨Geometry.coord p.1,Geometry.coord p.2,coord_nonnegative _,
      coord_mono (legal p hp).2,⟨p,hp,le_rfl,le_rfl⟩,?_,Or.inl ?_⟩
    · unfold Geometry.coord
      exact div_lt_div_of_pos_right (by exact_mod_cast b) (by norm_num)
    unfold Geometry.coord
    exact div_lt_div_of_pos_right (by exact_mod_cast a) (by norm_num)
  rintro ⟨x,z,_,_,⟨p,hp,a,b⟩,hz,hx⟩
  refine ⟨List.mem_finRange i,p,hp,decide_eq_true ⟨?_,?_⟩⟩
  · rcases hx with lt|⟨_,h0⟩
    · exact lt_of_not_ge fun w => (not_le.mpr lt) (a.trans (coord_mono w))
    rw [h0]
    exact (legal p hp).1
  exact lt_of_not_ge fun w => (not_le.mpr hz) (b.trans (coord_mono w))

theorem step_down : Down (Anchor.Path.Below ps) := by
  rintro _ _ _ _ ⟨p,hp,xa,zb⟩ _ _ _ _ a b
  exact ⟨p,hp,a.trans xa,b.trans zb⟩

theorem shared (legal : ∀ p ∈ ps, 0 < p.1 ∧ p.1 ≤ p.2)
    (ok : Feasible (Anchor.Path.Below ps)) (n : ℕ) :
    (∃ s : List Address, s.toFinset.card ≤ n ∧ Covered (Anchor.Path.Below ps) s) ↔
      (demand ps).length ≤ n := by
  classical
  have same : (demand ps).toFinset = minimum (Anchor.Path.Below ps) := by
    ext i
    simp only [List.mem_toFinset,forced legal,minimum,Finset.mem_filter,Finset.mem_univ,true_and]
  have nd : (demand ps).Nodup := (List.nodup_finRange 1753).filter _
  rw [cost step_down,← same,List.toFinset_card_of_nodup nd]
  exact ⟨And.right,fun t => ⟨ok,t⟩⟩

end CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.forced
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.step_down
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.LowerSet.shared
