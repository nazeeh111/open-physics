import CQC.CoverFactor
import CQC.CoverEquality
import CQC.CoverAnticommutation

/-! Commuting multiplication by a binary likelihood separates the two Pauli
coefficients. The qutrit argument then forces one of the two records to vanish. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

theorem separate_pauli (U : Frame A) {D E F G : Mat B}
    (h : (1 : Mat A) ⊗ₖ D + axis U ⊗ₖ E = (1 : Mat A) ⊗ₖ F + (-axis U) ⊗ₖ G) :
    D = F ∧ G + E = 0 := by
  have hc := congrArg (coordinates (basisPair ⟨U,1⟩)) h
  have ha (X Y : Mat AB) (V : Frame AB) :
      coordinates V (X + Y) = coordinates V X + coordinates V Y := by
    rw [coordinates,Matrix.mul_add,Matrix.add_mul]; rfl
  have hb : coordinates U (-axis U) = -signs := by
    rw [coordinates,Matrix.mul_neg,Matrix.neg_mul,axis_in_frame]
  have hp : coordinates U (axis U) = signs := axis_in_frame _
  simp only [ha,basis_transform,coordinates_one,coordinates_identity,hb,hp] at hc
  have h0 (j k : B) : D j k + E j k = F j k + -G j k := by
    simpa [signs] using congrArg (fun N : Mat AB => N (0,j) (0,k)) hc
  have h1 (j k : B) : D j k + -E j k = F j k + G j k := by
    simpa [signs] using congrArg (fun N : Mat AB => N (1,j) (1,k)) hc
  constructor
  · ext j k : 1
    linear_combination (1/2:ℂ) * h0 j k + (1/2:ℂ) * h1 j k
  · ext j k : 1
    rw [Matrix.add_apply,Matrix.zero_apply]
    linear_combination (1/2:ℂ) * h0 j k - (1/2:ℂ) * h1 j k

theorem commuting_scores {U V : Frame A} {T E C : Mat B} (hp : unbiased V U)
    (hc : Commute (1 + axis V ⊗ₖ C) (record U T E)) :
    Commute T C ∧ T * (E*C + C*E) = 0 := by
  have h := hc.eq
  rw [Matrix.add_mul,one_mul,Matrix.mul_add,Matrix.mul_one] at h
  have h' := add_left_cancel h
  unfold record at h'
  rw [Matrix.mul_smul,Matrix.smul_mul] at h'
  have h'' := smul_right_injective (Mat AB) (by norm_num : (1/2:ℝ) ≠ 0) h'
  have a := congrArg (fun K : Mat AB => (axis V ⊗ₖ (1 : Mat B)) * K) h''
  have v : axis V * (axis U * axis V) = -axis U := by
    rw [← Matrix.mul_assoc,axes_anti hp,Matrix.neg_mul,Matrix.mul_assoc,
      axis_square,Matrix.mul_one]
  have u : axis V * (axis V * axis U) = axis U := by
    rw [← Matrix.mul_assoc,axis_square,one_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul, Matrix.mul_one,one_mul,
    axis_square,v,u] at a
  obtain ⟨ht,he⟩ := separate_pauli U a
  refine ⟨ht.symm,?_⟩
  rw [Matrix.mul_add,← Matrix.mul_assoc, ← Matrix.mul_assoc T C, ← ht,Matrix.mul_assoc C]
  exact he

theorem either_record {Q R : Setting} {M : Mat AB} (hs : State M)
    (h : unbiased R.second Q.second) (p : unbiased R.first Q.first)
    (te : Commute (redB M) (scoreOp Q M))
    (hl : M = (1 + axis R.first ⊗ₖ scoreOp R M) * record Q.first (redB M) (scoreOp Q M))
    (hr : M = record Q.first (redB M) (scoreOp Q M) * (1 + axis R.first ⊗ₖ scoreOp R M)) :
    HasRecord Q M ∨ HasRecord R M := by
  obtain ⟨tc,t⟩ := commuting_scores p (hl.symm.trans hr)
  have he := score_resolves Q M
  have hc := score_resolves R M
  rcases qutrit_anticommutation (unbiased_reverse h) he hc te tc t with hz|hz
  · refine .inr ⟨_,_,hc,score_contraction R hs.1,tc,?_⟩
    conv_lhs => rw [hr,record,hz,kronecker_zero,add_zero,Matrix.smul_mul,
      Matrix.mul_add,Matrix.mul_one,← mul_kronecker_mul,one_mul]
    rfl
  · refine .inl ⟨_,_,he,score_contraction Q hs.1,te,?_⟩
    have h1 : redB M * scoreOp Q M * scoreOp R M = 0 := by
      rw [te.eq,Matrix.mul_assoc,hz,Matrix.mul_zero]
    conv_lhs => rw [hr,record,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,hz,h1,kronecker_zero,
      kronecker_zero,add_zero,add_zero]
    rfl

end CQC.Cover.Physical
