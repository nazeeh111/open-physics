import CQC.CoverFairCases

/-! Independent application with explicit matrix hypotheses. The equality case
can be used without selecting a spectral basis of any input matrix. -/

noncomputable section
open Matrix CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker

namespace CQC.AxisAudit

def zeroReadout (S : Setting) (M : Mat (Fin 2 × Fin 3)) :=
  (∑ j, bornTable S M 0 j) = (∑ j, bornTable S M 1 j)

theorem fair_of_table (S : Setting) (M : Mat AB) (h : zeroReadout S M) :
    CQC.Cover.Boundary.mean (bornTable S M) = 0 := by
  rw [CQC.Cover.Boundary.mean,Finset.sum_sub_distrib,sub_eq_zero]
  exact h

variable {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} {Q R : Setting}

theorem fair_statement (hs : M.PosSemidef) (ht : M.trace = 1)
    (ha : ∀ i j, Complex.normSq ((star (Q.first : Mat (Fin 2)) * (R.first : Mat (Fin 2))) i j) = 1/2)
    (hu : zeroReadout Q M ∨ zeroReadout R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  fair_both_orders ⟨hs,ht⟩ (by simpa [unbiased,CQC.Cover.Physical.A] using ha)
    (hu.imp (fair_of_table Q M) (fair_of_table R M))

def encoded (S : Setting) (M : Mat AB) :=
  ∃ (E : Mat (Fin 3)) (e : Fin 3 → ℝ),
    star (S.second : Mat (Fin 3)) * E * (S.second : Mat (Fin 3)) =
      diagonal (fun j => (e j : ℂ)) ∧
    (∀ j, |e j| ≤ 1) ∧ Commute (redB M) E ∧
    M = (1/2 : ℝ) • ((1 : Mat (Fin 2)) ⊗ₖ redB M + axis S.first ⊗ₖ (redB M * E))

theorem equality_statement (hs : M.PosSemidef) (ht : M.trace = 1)
    (ha : ∀ i j, Complex.normSq ((star (Q.first : Mat (Fin 2)) * (R.first : Mat (Fin 2))) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (Q.second : Mat (Fin 3)) * (R.second : Mat (Fin 3))) i j) = 1/3)
    (hu : zeroReadout Q M ∨ zeroReadout R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) =
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ↔
      M = redA M ⊗ₖ redB M ∨ encoded Q M ∨ encoded R M := by
  rw [eq_comm,← sub_eq_zero]
  have hp : paired Q R := ⟨by simpa [unbiased,CQC.Cover.Physical.A] using ha,by simpa [unbiased,CQC.Cover.Physical.B] using hb⟩
  exact axis_equality ⟨hs,ht⟩ hp (hu.imp (fair_of_table Q M) (fair_of_table R M))

end CQC.AxisAudit

#print axioms CQC.AxisAudit.fair_statement
#print axioms CQC.AxisAudit.equality_statement
#print axioms CQC.Cover.Physical.equality_of_biased_strict
#print axioms CQC.Cover.Physical.equality_from_regions
