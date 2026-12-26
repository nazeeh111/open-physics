import CQC.CoverRecord
import CQC.CoverEnsemble
import CQC.CoverMatrixPinch

/-! Conditional states before the second local measurement. No choice of
basis in a zero eigenspace or division by an outcome probability is needed. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

theorem trace_separates {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : Mat ι}
    (h : ∀ Y, trace (M * Y) = trace (N * Y)) : M = N := by
  ext i j : 1
  let P : Mat ι := fun k l => if k = j then if l = i then 1 else 0 else 0
  simpa [P, Matrix.trace, Matrix.mul_apply] using h P

theorem redA_coordinates (Q : Setting) (M : Mat AB) :
    redA (coordinates (basisPair Q) M) = coordinates Q.first (redA M) := by
  apply trace_separates
  intro Y
  change trace (redA (star (tensor Q) * M * tensor Q) * Y) = _
  rw [← local_trace, coordinates, trace_move, trace_move, tensor_star,tensor,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, onto, local_trace]

theorem redB_coordinates (Q : Setting) (M : Mat AB) :
    redB (coordinates (basisPair Q) M) = coordinates Q.second (redB M) := by
  apply trace_separates
  intro Y
  change trace (redB (star (tensor Q) * M * tensor Q) * Y) = _
  rw [← second_trace, coordinates, trace_move, trace_move, tensor_star,tensor,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, onto, second_trace]

def rowsAB := Equiv.refl AB
def colsAB := Equiv.prodComm B A

def condB (U : Frame A) (M : Mat AB) := slab rowsAB (basisPair ⟨U,1⟩) M
def condA (V : Frame B) (M : Mat AB) := slab colsAB (basisPair ⟨1,V⟩) M

theorem condB_psd (U : Frame A) {M : Mat AB} (h : M.PosSemidef) (i : A) :
    (condB U M i).PosSemidef := slab_psd _ _ h _

theorem condA_psd (V : Frame B) {M : Mat AB} (h : M.PosSemidef) (j : B) :
    (condA V M j).PosSemidef := slab_psd _ _ h _

theorem condB_total (U : Frame A) (M : Mat AB) :
    ∑ i, condB U M i = redB M := by
  change redB (coordinates (basisPair ⟨U,1⟩) M) = _
  rw [redB_coordinates]
  change star (1 : Mat B) * redB M * 1 = _
  simp

theorem condA_total (V : Frame B) (M : Mat AB) :
    ∑ j, condA V M j = redA M := by
  change redA (coordinates (basisPair ⟨1,V⟩) M) = _
  rw [redA_coordinates]
  change star (1 : Mat A) * redA M * 1 = _
  simp

theorem nested_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Frame ι) (M : Mat ι) :
    coordinates (U*V) M = coordinates V (coordinates U M) := by
  change star ((U : Mat ι) * (V : Mat ι)) * M * ((U : Mat ι) * (V : Mat ι)) = _
  rw [Matrix.star_mul]
  simp only [coordinates, Matrix.mul_assoc]

theorem condB_coordinates (Q : Setting) (M : Mat AB) (i : A) :
    coordinates Q.second (condB Q.first M i) = slab rowsAB (basisPair Q) M i := by
  let D := basisPair ⟨Q.first,1⟩
  have eq : basisPair Q = refinedFrame rowsAB D (fun _ => Q.second) := by
    apply Subtype.ext
    change (Q.first : Mat A) ⊗ₖ (Q.second : Mat B) =
      ((Q.first : Mat A) ⊗ₖ (1 : Mat B)) * grouped rowsAB (fun _ => Q.second)
    have h : grouped rowsAB (fun _ => Q.second) = (1 : Mat A) ⊗ₖ (Q.second : Mat B) := by
      ext ⟨j,k⟩ ⟨l,r⟩ : 1
      simp [grouped,rowsAB,kronecker_apply,one_apply,ite_mul]
    rw [h, ← mul_kronecker_mul, Matrix.mul_one, one_mul]
  rw [eq,refined_block]
  rfl

theorem condA_coordinates (Q : Setting) (M : Mat AB) (j : B) :
    coordinates Q.first (condA Q.second M j) = slab colsAB (basisPair Q) M j := by
  let D := basisPair ⟨1,Q.second⟩
  have eq : basisPair Q = refinedFrame colsAB D (fun _ => Q.first) := by
    apply Subtype.ext
    change (Q.first : Mat A) ⊗ₖ (Q.second : Mat B) =
      ((1 : Mat A) ⊗ₖ (Q.second : Mat B)) * grouped colsAB (fun _ => Q.first)
    have h : grouped colsAB (fun _ => Q.first) = (Q.first : Mat A) ⊗ₖ (1 : Mat B) := by
      ext ⟨i,k⟩ ⟨l,r⟩ : 1
      simp [grouped,colsAB,kronecker_apply,one_apply,mul_ite]
    rw [h, ← mul_kronecker_mul, Matrix.mul_one, one_mul]
  rw [eq,refined_block]
  rfl

theorem condB_table (Q : Setting) (M : Mat AB) (i : A) :
    observed Q.second (condB Q.first M i) = bornTable Q M i := by
  funext j
  rw [observed,condB_coordinates]
  rfl

theorem condA_table (Q : Setting) (M : Mat AB) (j : B) :
    observed Q.first (condA Q.second M j) = Function.swap (bornTable Q M) j := by
  funext i
  rw [observed,condA_coordinates]
  rfl

theorem entropy_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Frame ι) {M : Mat ι} (hm : M.PosSemidef) :
    vonNeumann (coordinates U M) = vonNeumann M := by
  obtain ⟨V,l,hv,_⟩ := state_spectrum hm
  let W : Frame ι := U⁻¹ * V
  have hs : Resolves (coordinates U M) W l := by
    change coordinates W (coordinates U M) = _
    rw [← nested_coordinates, show U * W = V by simp [W]]
    exact hv
  rw [entropy_eq (coordinates_psd U hm).isHermitian hs,entropy_eq hm.isHermitian hv]

theorem entropy_grid (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    bits (observed (basisPair Q) M) + vonNeumann M ≤
      (∑ i, vonNeumann (condB Q.first M i)) + ∑ j, vonNeumann (condA Q.second M j) := by
  have h := cross_entropy rowsAB colsAB (basisPair Q) hm
    (fun _ _ h1 h2 => Prod.ext h1 h2)
  simp_rw [← condA_coordinates, ← condB_coordinates,
    fun j => entropy_coordinates Q.first (condA_psd Q.second hm j),
    fun i => entropy_coordinates Q.second (condB_psd Q.first hm i)] at h
  exact h

end CQC.Cover.Physical
