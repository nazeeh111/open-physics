import CQC.ExplicitBits

noncomputable section
namespace CQC.Cover.Support
open CQC.Cover.Boundary CQC.Cover.Physical
open scoped Matrix ComplexOrder

example (a b : ℝ) : summand 0 a b = 0 := by simp [summand]

-- One occupied outcome, one empty row and two empty columns.
example : measured (fun i j => if i = 0 ∧ j = 0 then 1 else 0) = 0 := by
  simp only [measured,summand,CQC.Entropy.firstMarg,CQC.Entropy.secondMarg,
    Fin.sum_univ_two,Fin.sum_univ_three]
  norm_num [show (2 : Fin 3) ≠ 0 by decide]

example (h : (0 : Mat AB).PosSemidef) : spectral h = 0 := by
  rw [spectral_eq, entropy_eq h.isHermitian (U := 1) (l := fun _ => 0) (by
    simp [Resolves,diagR])]
  simp [CQC.Entropy.bits,CQC.Entropy.entropy]

end CQC.Cover.Support

#print axioms CQC.Cover.Support.positive_marginals
#print axioms CQC.Cover.Support.summand_eq
#print axioms CQC.Cover.Support.measured_eq
#print axioms CQC.Cover.Support.spectral_eq
#print axioms CQC.Cover.Support.paired_frames
#print axioms CQC.Cover.Support.support_bound
