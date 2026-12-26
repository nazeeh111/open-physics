import CQC.CoverFairPhysical

/-! Conditional-score matrices from binary Born tables, and exact recovery of
the two qutrit blocks when their measurement loses no information. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

def scoreAt (p : Table) (j : B) : ℝ := (p 0 j - p 1 j) / (p 0 j + p 1 j)

def scoreOp (Q : Setting) (M : Mat AB) : Mat B :=
  likelihood Q.second (scoreAt (bornTable Q M))

theorem score_resolves (Q : Setting) (M : Mat AB) :
    Resolves (scoreOp Q M) Q.second (scoreAt (bornTable Q M)) :=
  likelihood_resolves _ _

theorem score_contraction (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) (j : B) :
    |scoreAt (bornTable Q M) j| ≤ 1 := by
  have h := born_nonnegative Q hm 0 j
  have k := born_nonnegative Q hm 1 j
  unfold scoreAt
  rcases (add_nonneg h k).eq_or_lt with he|he
  · rw [← he,div_zero,abs_zero]
    norm_num
  rw [abs_div,abs_of_pos he,div_le_iff₀ he,abs_le]
  constructor <;> linarith

theorem score_law (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) (i : A) (j : B) :
    bornTable Q M i j = law (scoreAt (bornTable Q M) j) i * observed Q.second (redB M) j := by
  rw [← col_law,secondMarg,Fin.sum_univ_two]
  have h := born_nonnegative Q hm 0 j
  have k := born_nonnegative Q hm 1 j
  rcases (add_nonneg h k).eq_or_lt with he|he
  · rw [← he,mul_zero]
    fin_cases i <;> dsimp <;> linarith
  fin_cases i <;> norm_num [scoreAt,law,signAt] <;> field_simp <;> ring

theorem likelihood_law (U : Frame B) (e : B → ℝ) (i : A) :
    likelihood U (fun j => law (e j) i) =
    (1/2 : ℝ) • (1 + signAt i • likelihood U e) := by
  apply coordinates_injective U
  rw [show coordinates U (likelihood U (fun j => law (e j) i)) = _ from
    likelihood_resolves _ _]
  have h : coordinates U (likelihood U e) = diagR e := likelihood_resolves _ _
  unfold coordinates at h ⊢
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    isometry,Matrix.mul_smul,Matrix.smul_mul,h]
  ext j k : 1
  by_cases hj : j = k
  · subst k
    simp only [diagR,diagonal_apply_eq,smul_apply,add_apply,one_apply_eq,Complex.real_smul,law]
    push_cast
    ring
  · simp [diagR,diagonal_apply,hj,one_apply]

theorem tight_blocks {Q : Setting} {M : Mat AB} (hm : M.PosSemidef)
    (h : qubitLabel Q.first M ≤ mutualBits (bornTable Q M)) :
    Commute (redB M) (scoreOp Q M) ∧
    ∀ i, condB Q.first M i = (1/2 : ℝ) •
      (redB M + signAt i • (redB M * scoreOp Q M)) := by
  let E := scoreOp Q M
  let T := redB M
  have b (i : A) : condB Q.first M i = (1/2 : ℝ) • (T + signAt i • (E*T)) ∧
      condB Q.first M i = (1/2 : ℝ) • (T + signAt i • (T*E)) := by
    have e := (qubit_measurement Q hm).2 h i (fun j => law (scoreAt (bornTable Q M) j) i)
      (score_law Q hm i)
    rw [likelihood_law,Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at e
    exact e
  refine ⟨?_,fun i => (b i).2⟩
  have e := (b 0).2.symm.trans (b 0).1
  have eq := smul_right_injective (M := Mat B) (by norm_num : (1/2 : ℝ) ≠ 0) e
  simpa [signAt] using add_left_cancel eq

end CQC.Cover.Physical
