import CQC.GramLift

/-! End-to-end positive, singular and deliberately corrupted examples. -/

noncomputable section
namespace CQC.Cover.Packed.Audit

def initial : List ℕ :=
  [collect width [center+reserve,center],collect width [center,center+reserve]]

def columns : Columns 2 := [[(0,1)],[(1,1)],[(0,1),(1,1)]]

def target : List ℕ := [
  collect width [center+reserve,center,center+reserve],
  collect width [center,center+reserve,center+reserve],
  collect width [center+reserve,center+reserve,center+2*reserve]]

theorem base_pass : valid 2 (entry 2 initial) [] = true := by decide +kernel

example : valid 0 0 [] = false := by decide +kernel

/- The first diagonal entry of the decoded matrix becomes -1. -/
theorem bad_pivot : valid 2 (entry 2 initial - (reserve+1)) [] = false := by decide +kernel

theorem agrees : raised columns (entry 2 initial) = entry 3 target := by decide +kernel

example : raised columns (entry 2 initial) ≠ entry 3 target + 1 := by decide +kernel

theorem full_positive (z : Fin 3 → ℂ) : 0 ≤ value (decoded 3 (entry 3 target)) z :=
  certified_image (L := columns) (by decide +kernel) (by decide +kernel) base_pass agrees z

theorem null_vector (i : Fin 3) :
    let a := decoded 3 (entry 3 target)
    a i 0 + a i 1 - a i 2 = 0 := by
  revert i
  decide +kernel

end CQC.Cover.Packed.Audit

#print axioms CQC.Cover.Packed.decompose
#print axioms CQC.Cover.Packed.certified
#print axioms CQC.Cover.Packed.congruence_value
#print axioms CQC.Cover.Packed.raised_correct
#print axioms CQC.Cover.Packed.certified_image
#print axioms CQC.Cover.Packed.Audit.bad_pivot
#print axioms CQC.Cover.Packed.Audit.full_positive
#print axioms CQC.Cover.Packed.Audit.null_vector
