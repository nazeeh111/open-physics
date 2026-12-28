import CQC.TrineStructure
import CQC.TrineChange

/-! Reindex both sums in the Born rule by the three orthogonal
planes. Within each plane only four entries contribute. -/
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped ComplexConjugate Matrix ComplexOrder Kronecker
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3800000

theorem by_pairs (π : Perm) (f : AB → ℂ) :
    (∑ p, f p) = ∑ j, ∑ i, f (order π (j,i)) := by
  rw [← Equiv.sum_comp (order π) f,Fintype.sum_prod_type]

namespace Displays
variable {M : Mat AB} {F : Setting} {π : Perm} {D : Fin 3 → Sector}
variable (H : Displays M F π D)
include H

theorem one_sum (z : AB → ℂ) (j : Fin 3) (i : Fin 2) :
    (∑ b, conj (z (order π (j,i))) * coordinates (basisPair F) M (order π (j,i)) b * z b) =
    ∑ v, conj (z (order π (j,i))) * (D j).kernel i v * z (order π (j,v)) := by
  rw [by_pairs π]
  simp only [H.entries,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [sum_eq_single j]
  · simp
  · intro k _ h
    simp [Ne.symm h]
  · simp

theorem both_sums (z : AB → ℂ) :
    (∑ a, ∑ b, conj (z a) * coordinates (basisPair F) M a b * z b) =
    ∑ j, ∑ u, ∑ v,
      conj (z (order π (j,u))) * (D j).kernel u v * z (order π (j,v)) := by
  rw [by_pairs π]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun u _ => H.one_sum z j u))

theorem row_zero (R : Setting) (k : Fin 3) :
    bornTable R M 0 k = ∑ j, (amplitude (D j)
      (firstU F R 0 0) (firstU F R 1 0) (secondU F R j k) (secondU F R (π j) k)).re := by
  let Z := firstU F R ⊗ₖ secondU F R
  let z := fun a => Z a (0,k)
  have h : bornTable R M 0 k =
      (∑ a, ∑ b, conj (z a) * coordinates (basisPair F) M a b * z b).re :=
    CQC.Trine.born_sum F R M (0,k)
  rw [h,H.both_sums,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  have a : z (order π (j,0)) = firstU F R 0 0 * secondU F R j k := rfl
  have b : z (order π (j,1)) = firstU F R 1 0 * secondU F R (π j) k := rfl
  simp only [Fin.sum_univ_two,a,b,amplitude,add_assoc]

theorem flat (R : Setting) (hR : unbiased F.second R.second) :
    secondMarg (bornTable R M) = fun _ => 1/3 := by
  have ch : Resolves (redB M) F.second (observed F.second (redB M)) := by
    change coordinates F.second (redB M) = _
    ext i j : 1
    by_cases e : i=j
    · subst j
      rw [diagR,diagonal_apply_eq,observed_real _ (redB_psd H.state.1)]
    rw [diagR,diagonal_apply_ne _ e,H.second_diagonal i j e]
  have f := view_flat ch (unbiased_reverse hR)
  funext j
  have eq (k : Fin 3) :
      secondMarg (bornTable R M) k = secondMarg (bornTable R M) j := by
    rw [second_table,second_table]
    exact congrArg Complex.re (f k j)
  have h : ∑ k, secondMarg (bornTable R M) k = 1 := by
    unfold secondMarg
    rw [sum_comm,born_total,H.state.2,Complex.one_re]
  rw [Fin.sum_univ_three,eq 0,eq 1,eq 2] at h
  linarith only [h]

#print axioms by_pairs
#print axioms both_sums
#print axioms row_zero
#print axioms flat
end Displays
end CQC.Trine
