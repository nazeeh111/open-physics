import CQC.ExplicitBits

/-! A singular mixed state with one bit of correlation. -/
noncomputable section
namespace CQC.Cover.Support.Check
open CQC.Entropy CQC.Cover.Physical Matrix
open scoped Matrix ComplexOrder Kronecker

def masses (p : AB) : ℝ := if p.1.val = p.2.val then 1/2 else 0

def mixed : Mat AB := diagR masses

theorem normalized : State mixed := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    apply Complex.le_def.mpr
    exact ⟨by change 0 ≤ masses i; unfold masses; split <;> norm_num, rfl⟩
  · rw [mixed,diagR,trace_diagonal]
    norm_num [AB,Physical.A,Physical.B,masses,Fintype.sum_prod_type,
      Fin.sum_univ_two,Fin.sum_univ_three]

theorem two_masses (p : AB) :
    masses p ≠ 0 ↔ p = (0,0) ∨ p = (1,1) := by
  have h : ∀ q : AB, q.1.val = q.2.val ↔ q = (0,0) ∨ q = (1,1) := by decide
  rw [← h p]
  by_cases e : p.1.val = p.2.val <;> simp [masses,e]

theorem one_bit_entropy : spectral normalized.1 = 1 := by
  have r : Resolves mixed 1 masses := by simp [Resolves,mixed]
  rw [spectral_eq,entropy_eq normalized.1.isHermitian r,bits,entropy,
    div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have e : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  norm_num [AB,Physical.A,Physical.B,masses,Fintype.sum_prod_type,
    Fin.sum_univ_two,Fin.sum_univ_three,e,Real.log_inv]
  ring

theorem observed : bornTable ⟨1,1⟩ mixed = fun i j => masses (i,j) := by
  have h : tensor ⟨1,1⟩ = 1 := by
    change (1 : Mat Physical.A) ⊗ₖ (1 : Mat Physical.B) = 1
    rw [one_kronecker_one]
  funext i j
  simp [bornTable,h,mixed,diagR]

theorem empty_column (i : Physical.A) : bornTable ⟨1,1⟩ mixed i 2 = 0 := by
  rw [observed]
  fin_cases i <;> norm_num [masses]

theorem one_bit_observed : measured (bornTable ⟨1,1⟩ mixed) = 1 := by
  rw [measured_eq (born_nonnegative _ normalized.1),observed,mutualBits,
    div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have e : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
  norm_num [information,entropy,firstMarg,secondMarg,masses,
    Fin.sum_univ_two,Fin.sum_univ_three,e,Real.log_inv]
  ring

end CQC.Cover.Support.Check

#print axioms CQC.Cover.Support.Check.normalized
#print axioms CQC.Cover.Support.Check.two_masses
#print axioms CQC.Cover.Support.Check.one_bit_entropy
#print axioms CQC.Cover.Support.Check.observed
#print axioms CQC.Cover.Support.Check.empty_column
#print axioms CQC.Cover.Support.Check.one_bit_observed
