import CQC.TrineDirection
import CQC.CoverConditional
import CQC.CoverThree
import CQC.CoverMarginals

/-! General coordinate identities used to evaluate one outcome of a
rank-one product measurement. They do not require any sparsity, and
the qubit change of basis may have zero entries. -/
open Matrix Finset CQC.Cover.Physical
open scoped ComplexConjugate Matrix ComplexOrder Kronecker
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3000000

def firstU (F R : Setting) : Mat (Fin 2) :=
  star (F.first : Mat (Fin 2)) * (R.first : Mat (Fin 2))
def secondU (F R : Setting) : Mat (Fin 3) :=
  star (F.second : Mat (Fin 3)) * (R.second : Mat (Fin 3))

theorem first_column (F R : Setting) :
    Complex.normSq (firstU F R 0 0)+Complex.normSq (firstU F R 1 0) = 1 := by
  have h : star (firstU F R) * firstU F R = 1 := by
    unfold firstU
    rw [Matrix.star_mul,star_star,Matrix.mul_assoc,← Matrix.mul_assoc (F.first : Mat (Fin 2)),
      onto,Matrix.one_mul,isometry]
  have e := congrArg (fun L : Mat (Fin 2) => L 0 0) h
  change (star (firstU F R) * firstU F R) 0 0 = (1 : Mat (Fin 2)) 0 0 at e
  rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply_eq] at e
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] at e
  have c : (↑(Complex.normSq (firstU F R 0 0)) : ℂ)+
      ↑(Complex.normSq (firstU F R 1 0)) = 1 := by
    rw [← Complex.mul_conj,← Complex.mul_conj,mul_comm (firstU F R 0 0),mul_comm (firstU F R 1 0)]
    exact e
  exact_mod_cast c

theorem second_column {F R : Setting} (h : unbiased F.second R.second) (j k : Fin 3) :
    Complex.normSq (secondU F R j k) = 1/3 := by
  simpa only [B,Fintype.card_fin,Nat.cast_ofNat] using h j k

theorem tensor_transition (F R : Setting) :
    firstU F R ⊗ₖ secondU F R = star (tensor F) * tensor R := by
  rw [tensor_star,tensor,← mul_kronecker_mul]
  rfl

theorem in_coordinates (F R : Setting) (M : Mat AB) :
    let Z := firstU F R ⊗ₖ secondU F R
    star (tensor R) * M * tensor R =
      star Z * coordinates (basisPair F) M * Z := by
  intro Z
  have h : Z = star (tensor F)*tensor R := tensor_transition _ _
  rw [h,Matrix.star_mul,star_star]
  change _ = star (tensor R) * tensor F * (star (tensor F) * M * tensor F) *
    (star (tensor F)*tensor R)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tensor F),tensor_right,Matrix.one_mul,
      ← Matrix.mul_assoc (tensor F),tensor_right,Matrix.one_mul]

theorem born_sum (F R : Setting) (M : Mat AB) (i : AB) :
    let Z := firstU F R ⊗ₖ secondU F R
    bornTable R M i.1 i.2 =
      (∑ a, ∑ b, conj (Z a i) * coordinates (basisPair F) M a b * Z b i).re := by
  intro Z
  unfold bornTable
  rw [in_coordinates F R M]
  change ((star Z * coordinates (basisPair F) M * Z) i i).re = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  all_goals rfl

#print axioms first_column
#print axioms second_column
#print axioms tensor_transition
#print axioms in_coordinates
#print axioms born_sum
end CQC.Trine
