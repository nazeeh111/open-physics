import Cloning.Dilation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Completely positive trace-preserving responses

In matrix unit coordinates, C (i,a) (j,b) is the (a,b) entry of
the image of |i⟩⟨j|. Complete positivity is tested on every finite
extension. The output index is a pair of qubits throughout. -/

namespace Cloning.Game
open scoped ComplexOrder Kronecker
open Matrix
noncomputable section

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

def amplify (C : Mat (I × X)) (M : Mat (H × I)) : Mat (H × X) :=
  fun p q => ∑ i, ∑ j, M (p.1,i) (q.1,j) * C (i,p.2) (j,q.2)

def onMatrix (C : Mat (I × X)) (M : Mat I) : Mat X :=
  fun a b => ∑ i, ∑ j, M i j * C (i,a) (j,b)

def cptp (C : Mat (I × X)) : Prop :=
  (∀ (E : Type) (_ : Fintype E) (M : Mat (E × I)), M.PosSemidef → (amplify C M).PosSemidef) ∧
    ∀ M, (onMatrix C M).trace = M.trace

private theorem exchange {K : Type} [Fintype K] (z : I → J → H → K → ℂ) :
    ∑ i, ∑ j, ∑ h, ∑ k, z i j h k = ∑ h, ∑ k, ∑ i, ∑ j, z i j h k := by
  have t : (∑ u : I × J, ∑ v : H × K, z u.1 u.2 v.1 v.2) =
      ∑ v : H × K, ∑ u : I × J, z u.1 u.2 v.1 v.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using t

private theorem square (M : Mat I) (h : M.PosSemidef) : ∃ V : Mat I, M = V * Vᴴ := by
  obtain ⟨A,hA⟩ := posSemidef_iff_eq_transpose_mul_self.mp h
  exact ⟨Aᴴ, by rwa [conjTranspose_conjTranspose]⟩

/-- The Choi test follows by applying the extended map to a rank-one
matrix. Conversely a Gram factor gives a Gram factor after amplification. -/
theorem choiCriterion [DecidableEq I] (C : Mat (I × X)) :
    cptp C ↔ C.PosSemidef ∧ ∀ i j, ∑ a, C (i,a) (j,a) = (1 : Mat I) i j := by
  constructor
  · rintro ⟨hp,ht⟩
    constructor
    · let v : Matrix (I × I) Unit ℂ := fun i _ => (1 : Mat I) i.1 i.2
      have e : amplify C (v * vᴴ) = C := by
        ext ⟨i,a⟩ ⟨j,b⟩
        simp [amplify, v, Matrix.mul_apply, Matrix.one_apply]
      rw [← e]
      exact hp I _ _ (posSemidef_self_mul_conjTranspose v)
    · intro i j
      let v : Mat I := fun a b => (1 : Mat I) i a * (1 : Mat I) j b
      simpa [onMatrix, v, Matrix.trace, Matrix.diag, Matrix.one_apply] using ht v
  · rintro ⟨hp,ht⟩
    constructor
    · intro E f M hM
      obtain ⟨A,he⟩ := square C hp
      obtain ⟨B,hm⟩ := square M hM
      let V : Matrix (E × X) ((E × I) × (I × X)) ℂ :=
        fun p v => ∑ i, B (p.1,i) v.1 * A (i,p.2) v.2
      have e : amplify C M = V * Vᴴ := by
        ext ⟨r,a⟩ ⟨s,b⟩
        rw [he,hm]
        conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [amplify, Matrix.mul_apply, Matrix.conjTranspose_apply, V, star_sum,
          StarMul.star_mul, Finset.sum_mul_sum]
        rw [exchange]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [e]
      exact posSemidef_self_mul_conjTranspose V
    · intro M
      unfold onMatrix Matrix.trace Matrix.diag
      change ∑ a, ∑ i, ∑ j, M i j * C (i,a) (j,a) = ∑ i, M i i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ht]
      simp [Matrix.one_apply]

variable {n : ℕ}

/-- Assemble the matrix of output coefficients. -/
def matrixUnits (A : Matrix (Player n) I ℂ) : Mat (I × X) :=
  fun p q => ∑ k, A (p.2.1,p.2.2,k) p.1 * star (A (q.2.1,q.2.2,k) q.1)

omit [Fintype I] in
theorem krausTrace (A : Matrix (Player n) I ℂ) (i j : I) :
    ∑ a, matrixUnits A (i,a) (j,a) = (Aᴴ * A) j i := by
  simp only [matrixUnits, X, Player, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  simp_rw [mul_comm (A _ i)]

theorem isometryChannel [DecidableEq I] (A : Matrix (Player n) I ℂ) (h : Aᴴ * A = 1) :
    cptp (matrixUnits A) := by
  rw [choiCriterion]
  constructor
  · let V : Matrix (I × X) (Fin n) ℂ := fun p k => A (p.2.1,p.2.2,k) p.1
    have e : matrixUnits A = V * Vᴴ := by
      ext a b
      simp only [matrixUnits, V, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [e]
    exact posSemidef_self_mul_conjTranspose _
  · intro i j
    rw [krausTrace,h]
    simp [Matrix.one_apply, eq_comm]

/-- A common Kraus count works for every channel with this input basis.
These operators are obtained directly from the Choi Gram factor. -/
theorem stackChannel [DecidableEq I] (C : Mat (I × X)) (h : cptp C) :
    ∃ A : Matrix (Player (Fintype.card (I × X))) I ℂ, Aᴴ * A = 1 ∧ matrixUnits A = C := by
  obtain ⟨hp,ht⟩ := (choiCriterion C).mp h
  obtain ⟨V,hV⟩ := square C hp
  let e := (Fintype.equivFin (I × X)).symm
  let A : Matrix (Player (Fintype.card (I × X))) I ℂ :=
    fun p i => V (i,p.1,p.2.1) (e p.2.2)
  have hA : matrixUnits A = C := by
    rw [hV]
    ext p q
    simp only [matrixUnits,A,Matrix.mul_apply,Matrix.conjTranspose_apply]
    exact e.sum_comp (fun k => V p k * star (V q k))
  refine ⟨A,?_,hA⟩
  ext i j
  rw [← krausTrace,hA,ht]
  simp [Matrix.one_apply,eq_comm]

end
end Cloning.Game
