import CQC.CoverReadout
import CQC.CoverRecord

/-! The likelihood of the joint readout of a pinched state is a Pauli
matrix times the qutrit score, plus the identity. A zero probability
column has score zero, so that its two likelihoods are one. -/
noncomputable section
namespace CQC.Cover.Physical.Fair
open Matrix Finset CQC.Entropy
open scoped Matrix ComplexOrder Kronecker

def score (p : Boundary.Table) (j : B) := (p 0 j - p 1 j) / secondMarg p j

theorem score_bound {p : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j) (j : B) :
    |score p j| ≤ 1 := by
  have h0 := hp 0 j
  have h1 := hp 1 j
  rw [score, abs_div, secondMarg, Fin.sum_univ_two, abs_of_nonneg (add_nonneg h0 h1)]
  rcases (add_nonneg h0 h1).eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h,one_mul,abs_le]
  constructor <;> linarith only [h0,h1]

theorem score_law {p : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j) (i : A) (j : B) :
    p i j = law (score p j) i * secondMarg p j := by
  have ht (a : A) : 0 ≤ p a j := hp a j
  have hv : secondMarg p j = p 0 j + p 1 j := Fin.sum_univ_two _
  by_cases h : secondMarg p j = 0
  · rw [h,mul_zero]
    exact le_antisymm ((single_le_sum (f := fun a => p a j) (fun a _ => ht a)
      (mem_univ i)).trans_eq h) (ht i)
  rw [law,score]
  field_simp [h]
  rw [hv]
  fin_cases i <;> norm_num [signAt] <;> ring

def gain (c : B → ℝ) : AB → ℝ := fun a => 1 + signAt a.1 * c a.2

theorem gain_frame {C : Mat B} {c : B → ℝ} {Q : Setting} (h : Resolves C Q.second c) :
    likelihood (basisPair Q) (gain c) = 1 + axis Q.first ⊗ₖ C := by
  apply coordinates_injective (basisPair Q)
  rw [likelihood, coordinates_inFrame]
  change _ = star (tensor Q) * _ * tensor Q
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, tensor_left, tensor_star,
      tensor, ← mul_kronecker_mul, ← mul_kronecker_mul, axis_in_frame, h]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  by_cases hi : i = k
  · subst k
    by_cases hj : j = l
    · subst l
      simp only [Matrix.add_apply, one_apply_eq, kronecker_apply, diagR, diagonal_apply_eq,
        score_into_signs,gain,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
    · simp [diagR,diagonal_apply,hj,Matrix.one_apply,kronecker_apply]
  · simp [diagR,diagonal_apply,hi,Matrix.one_apply,kronecker_apply,signs]

theorem erased_joint {Q R : Setting} (h : unbiased Q.first R.first)
    (T E : Mat B) (i : A) (j : B) :
    bornTable Q (record R.first T E) i j = observed Q.second T j / 2 := by
  rw [bornTable,record_transform]
  simp only [smul_apply,add_apply,kronecker_apply,Matrix.one_apply_eq,one_mul,
    zero_diagonal h,zero_mul,add_zero,Complex.smul_re,smul_eq_mul]
  unfold observed coordinates
  ring

theorem pinched_law {Q R : Setting} {M : Mat AB} (h : unbiased Q.first R.first)
    (hf : ∀ i, firstMarg (bornTable Q M) i = 1/2) (E : Mat B) :
    observed (basisPair Q) (record R.first (redB M) E) =
      independent (observed (basisPair Q) M) := by
  funext ⟨i,j⟩
  change bornTable Q _ i j = firstMarg (bornTable Q M) i * secondMarg (bornTable Q M) j
  rw [erased_joint h,hf,second_table]
  unfold observed coordinates
  ring

theorem diagonal_entropy {M : Mat AB} {R : Setting} (hs : State M)
    (hz : coordinates R.first (redA M) 0 1 = 0) :
    vonNeumann (redA M) = bits (firstMarg (bornTable R M)) := by
  have ha := redA_psd hs.1
  apply entropy_eq ha.isHermitian (U := R.first)
  change coordinates R.first (redA M) = _
  have h2 := (coordinates_psd R.first ha).isHermitian.apply 1 0
  rw [hz,star_zero] at h2
  ext i k : 1
  by_cases h : i = k
  · subst k
    rw [diagR,diagonal_apply_eq, first_table]
    exact (observed_real R.first ha i).symm
  rw [diagR,diagonal_apply_ne _ h]
  fin_cases i <;> fin_cases k
  · exact (h rfl).elim
  · exact hz
  · exact h2.symm
  · exact (h rfl).elim

end CQC.Cover.Physical.Fair
