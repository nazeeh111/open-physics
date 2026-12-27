import CQC.MatrixSmallRows
import CQC.MatrixAtomRows
import CQC.CornerWhole
import CQC.BorderIndices

/-! The bounded small form reduces to five coordinates. Its
second form uses all seven, plus the two trial rows. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open TestMatrix

theorem silent_sym {A : Coeff} {i : Fin 7} (h : Silent A i) (j : Fin 7) :
    TestMatrix.sym A i j = 0 := by
  rw [TestMatrix.sym,(h j).1,(h j).2,add_zero,zero_div]

theorem bounded_quiet (r : Entry) (u v : ℝ) (p : Params) (x z : ℝ) :
    Quiet (small ((boundedCase p (r.boundedAtom u v)).system x z)) bs := by
  intro i hi
  have h := not_wide i hi
  exact silent_sym (((boundedCase p (r.boundedAtom u v)).inactive x z h).sub
    (Masks.bounded_atom r u v h))

theorem bounded_forms (r : Entry) (u v : ℝ) {p : Params} (x z : ℝ) (h : BBase p)
    (hs : TestMatrix.positive (bSmall ((boundedCase p (r.boundedAtom u v)).system x z)))
    (hl : TestMatrix.positive (bLarge ((boundedCase p (r.boundedAtom u v)).system x z))) :
    ((boundedCase p (r.boundedAtom u v)).system x z).Valid := by
  refine TestMatrix.bounded ?_ one_pos rfl (bounded_quiet r u v p x z) hs hl
  intro i
  fin_cases i
  · exact h.forward.1
  exact h.reverse.1

theorem tail_quiet (r : Entry) (u v : ℝ) (p : Params) (x z : ℝ) :
    Quiet (small ((tailCase p x z (r.freeAtom u v)).system z)) ts := by
  intro i hi
  have h := not_four i hi
  exact silent_sym ((tail_silent p x z (r.freeAtom u v) h).sub (Masks.free_atom r u v h))

theorem free_quiet (r : Entry) (u v : ℝ) (p : Params) (x z : ℝ) :
    Quiet (smallP ((freeCase p x z (r.freeAtom u v)).system x z)) us := by
  rintro (i | i) hi (j | j)
  · have h := not_four i hi
    exact silent_sym ((free_silent p x z (r.freeAtom u v) h).sub (Masks.free_atom r u v h)) j
  · exact free_top _ _ _ (not_four i hi)
  · cases hi
  cases hi

theorem zero_six {i : Fin 7} (hi : i = 2 ∨ i = 5) : i = 2 ∨ i = 5 ∨ i = 6 :=
  hi.imp_right Or.inl

end CQC.Cover.Boxes.Recorded
