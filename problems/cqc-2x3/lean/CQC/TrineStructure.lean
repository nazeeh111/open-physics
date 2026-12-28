import CQC.TrineAtom
import CQC.CoverConditional
import CQC.CoverMarginals

/-! Move between the product ordering and the three paired planes.
All assertions below follow from the matrix entries, without requiring
a spectral decomposition of the joint state as an extra input. -/
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped ComplexConjugate Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 4300000

abbrev Perm := Equiv.Perm (Fin 3)

def order (π : Perm) : Fin 3 × Fin 2 ≃ AB where
  toFun p := (p.2, if p.2=0 then p.1 else π p.1)
  invFun p := (if p.1=0 then p.2 else π.symm p.2,p.1)
  left_inv := by
    rintro ⟨j,i⟩
    by_cases e : i=0 <;> simp [e]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases e : i=0 <;> simp [e]

structure Displays (M : Mat AB) (F : Setting) (π : Perm) (D : Fin 3 → Sector) : Prop where
  state : State M
  moves : ∀ j, π j ≠ j
  entries : ∀ j k i l,
    coordinates (basisPair F) M (order π (j,i)) (order π (k,l)) =
      if j=k then (D j).kernel i l else 0

theorem diag_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Mat ι} (U : Frame ι) (hm : M.PosSemidef)
    (h : ∀ i j, i ≠ j → coordinates U M i j = 0) :
    vonNeumann M = bits (observed U M) := by
  apply entropy_eq hm.isHermitian (U := U)
  change coordinates U M = _
  ext i j : 1
  by_cases e : i=j
  · subst j
    rw [diagR,diagonal_apply_eq,observed_real U hm]
  rw [diagR,diagonal_apply_ne _ e,h i j e]

namespace Displays
variable {M : Mat AB} {F : Setting} {π : Perm} {D : Fin 3 → Sector}
variable (H : Displays M F π D)
include H

theorem lookup (r t : AB) :
    coordinates (basisPair F) M r t =
      if ((order π).symm r).1 = ((order π).symm t).1 then
        (D ((order π).symm r).1).kernel r.1 t.1 else 0 := by
  have k (u v : Fin 3 × Fin 2) :
      coordinates (basisPair F) M (order π u) (order π v) =
      if u.1=v.1 then (D u.1).kernel u.2 v.2 else 0 :=
    H.entries u.1 v.1 u.2 v.2
  have p := k ((order π).symm r) ((order π).symm t)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at p
  exact p

theorem slices (j : Fin 3) : slab (order π) (basisPair F) M j = (D j).kernel := by
  ext i k : 1
  change coordinates (basisPair F) M (order π (j,i)) (order π (j,k)) = _
  rw [H.entries,if_pos rfl]

theorem positive (j : Fin 3) : (D j).kernel.PosSemidef :=
  H.slices j ▸ slab_psd (order π) (basisPair F) H.state.1 j

theorem entropy : vonNeumann M = ∑ j, vonNeumann (D j).kernel := by
  have h : ∀ r t, coordinates (basisPair F) M r t =
      if ((order π).symm r).1 = ((order π).symm t).1 then
        coordinates (basisPair F) M r t else 0 := by
    intro r t
    split
    · rfl
    next e => rw [H.lookup,if_neg e]
  have z := (pinch_blocks (order π) (basisPair F) H.state.1 h).2
  simpa only [H.slices] using z

theorem diagonal (j : Fin 3) (i : Fin 2) :
    observed (basisPair F) M (order π (j,i)) = observed 1 (D j).kernel i := by
  unfold observed
  rw [H.entries,if_pos rfl]
  simp [coordinates]

theorem unit_weight : ∑ j, (D j).weight = 1 := by
  calc
    _ = ∑ j, ∑ i : Fin 2, observed (basisPair F) M (order π (j,i)) := by
      apply sum_congr rfl
      intro j _
      simp only [H.diagonal,Fin.sum_univ_two,← Bloch.mass_eq,Sector.mass]
    _ = ∑ r : Fin 3 × Fin 2, observed (basisPair F) M (order π r) :=
      (Fintype.sum_prod_type (fun r => observed (basisPair F) M (order π r))).symm
    _ = ∑ r, observed (basisPair F) M r := Equiv.sum_comp (order π) _
    _ = 1 := by rw [observed_total,H.state.2,Complex.one_re]

theorem second_diagonal (j k : Fin 3) (h : j ≠ k) :
    coordinates F.second (redB M) j k = 0 := by
  rw [← redB_coordinates F M]
  simp only [redB,Matrix.sum_apply,Matrix.submatrix_apply]
  apply sum_eq_zero
  intro i _
  rw [H.lookup]
  apply if_neg
  change (if i=0 then j else π.symm j) ≠ (if i=0 then k else π.symm k)
  by_cases a : i=0
  · simpa only [a,if_true] using h
  simp only [if_neg a]
  exact fun e => h (π.symm.injective e)

theorem second_entropy (Q : Setting) (hQ : Q.second=F.second) :
    vonNeumann (redB M) = bits (secondMarg (bornTable Q M)) := by
  rw [diag_entropy F.second (redB_psd H.state.1) H.second_diagonal]
  have e : secondMarg (bornTable Q M) = observed F.second (redB M) := by
    funext j
    rw [second_table,hQ]
    rfl
  rw [e]

theorem conditional_diagonal (j : Fin 3) (i l : Fin 2) (h : i ≠ l) :
    coordinates F.first (condA F.second M j) i l = 0 := by
  rw [condA_coordinates F M]
  change coordinates (basisPair F) M (i,j) (l,j) = 0
  rw [H.lookup]
  apply if_neg
  have e : π.symm j ≠ j := by
    intro g
    have z := congrArg π g
    rw [Equiv.apply_symm_apply] at z
    exact H.moves j z.symm
  change (if i=0 then j else π.symm j) ≠ (if l=0 then j else π.symm j)
  fin_cases i <;> fin_cases l
  · exact (h rfl).elim
  · exact Ne.symm e
  · exact e
  · exact (h rfl).elim

#print axioms lookup
#print axioms positive
#print axioms entropy
#print axioms unit_weight
#print axioms second_diagonal
#print axioms second_entropy
#print axioms conditional_diagonal
end Displays
end CQC.Trine
