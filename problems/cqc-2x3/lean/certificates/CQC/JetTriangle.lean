import CQC.JetReflection

/-! Check a proposed matrix at the nonzero upper entries, and compare the
remaining coordinates directly against zero or the reflected witness.
No condition on the sign, rank or support of the input jets is used. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle
open CQC.Cover.Grid Scaling
set_option maxHeartbeats 4500000
set_option maxRecDepth 131072

theorem symmetric (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) :
    active r L d i j = active r L d j i := by
  unfold active
  apply Finset.sum_congr rfl
  intro k _
  unfold boundedPart cell
  rw [(tables k.1 d (swap k.2 i) (swap k.2 j)).1]
  rw [times_comm (scaleAtJ _ _ (swap k.2 i)) (scaleAtJ _ _ (swap k.2 j))]

theorem absent (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7)
    (le : i ≤ j) (hz : used d i j = false) : active r L d i j = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have h := (tables k.1 d i j).2 le hz k.2
  simp only [boundedPart, cell, h, if_true, J.times, or_true, ite_self]

/-- The proposed table W must agree on its lower half as well. -/
noncomputable def recover (A W : Table (Fin 7)) (d : Bool) (i j : Fin 7) : J :=
  if i ≤ j then if used d i j then A i j else 0
  else W j i

theorem restore {r : Entry} {L : Leaf} {d : Bool} {A W : Table (Fin 7)}
    (ha : A = active r L d)
    (h : ∀ i j, recover A W d i j = W i j) : active r L d = W := by
  subst A
  have upper (i j : Fin 7) (le : i ≤ j) : active r L d i j = W i j := by
    have e := h i j
    rw [recover, if_pos le] at e
    split at e
    · exact e
    next ne => exact (absent r L d i j le (Bool.eq_false_iff.mpr ne)).trans e
  funext i j
  rcases le_or_gt i j with le|lt
  · exact upper i j le
  · have e := h i j
    rw [recover, if_neg (not_le.mpr lt)] at e
    exact (symmetric r L d i j).trans ((upper j i lt.le).trans e)

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.symmetric
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.absent
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Triangle.restore
