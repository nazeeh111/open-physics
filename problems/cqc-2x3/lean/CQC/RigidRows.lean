import CQC.RigidPair

/-! Entrywise control in a three-dimensional coordinate system.
The off-diagonal moduli agree. The phases need not agree. -/
noncomputable section
namespace CQC.Cover.Columns
open Finset
set_option maxHeartbeats 1400000

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

structure Flat (V : M3) (q h : ℝ) : Prop where
  q0 : 0 ≤ q
  small : h ≤ 2*q
  diag : ∀ i, ‖V i i‖ = h
  off : ∀ i j, i ≠ j → ‖V i j‖ = q

def size (T : M3) (i : Fin 3) : ℝ := ∑ j, ‖T j i‖

variable {V : M3} {q h : ℝ} {i j k : Fin 3}

theorem Flat.entry (hv : Flat V q h) (i j : Fin 3) :
    ‖V i j‖ ≤ 2*q := by
  by_cases he : i = j
  · subst j
    rw [hv.diag]
    exact hv.small
  rw [hv.off i j he]
  linarith only [hv.q0]

theorem sum_at {α : Type} [AddCommMonoid α] (f : Fin 3 → α)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∑ r, f r = f i + (f j + f k) := by
  have hu : ({i,j,k} : Finset (Fin 3)) = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    simp [ij,ik,jk]
  rw [← hu]
  simp [ij,ik,jk]

theorem single (V T : M3) (l s : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ‖V l i‖*‖T i s‖ ≤ ‖(V*T) l s‖ + (‖V l j‖*‖T j s‖ + ‖V l k‖*‖T k s‖) := by
  have he : V l i*T i s = (V*T) l s - (V l j*T j s + V l k*T k s) := by
    rw [Matrix.mul_apply,sum_at _ ij ik jk,add_sub_cancel_right]
  rw [← norm_mul, ← norm_mul, ← norm_mul,he]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))

theorem side (hv : Flat V q h) (T : M3) (l : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (li : l ≠ i) :
    q * size T i ≤ ‖(V*T) l i‖ + 3*q*(‖T j i‖+‖T k i‖) := by
  have e := single V T l i ij ik jk
  rw [hv.off _ _ li] at e
  rw [size,sum_at _ ij ik jk]
  linarith only [e,mul_le_mul_of_nonneg_right (hv.entry l j) (norm_nonneg (T j i)),
    mul_le_mul_of_nonneg_right (hv.entry l k) (norm_nonneg (T k i))]

theorem center (hv : Flat V q h) (T : M3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (big : q/2 ≤ h) :
    q * size T i ≤ 2*‖(V*T) i i‖ + 3*q*(‖T j i‖+‖T k i‖) := by
  have e := single V T i i ij ik jk
  rw [hv.diag,hv.off _ _ ij,hv.off _ _ ik] at e
  rw [size,sum_at _ ij ik jk]
  linarith only [e,mul_le_mul_of_nonneg_right big (norm_nonneg (T i i))]

theorem corner (hv : Flat V q h) (T : M3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (small : h ≤ q/2) :
    q * size T j ≤ 2*(‖(V*T) j j‖+‖(V*T) k j‖) + 5*q*‖T i j‖ := by
  have a := single V T j j jk.symm ik.symm ij.symm
  have b := single V T k j jk ij.symm ik.symm
  rw [hv.diag,hv.off _ _ jk,hv.off _ _ ij.symm] at a
  rw [hv.diag,hv.off _ _ jk.symm,hv.off _ _ ik.symm] at b
  rw [size,sum_at _ ij ik jk]
  linarith only [a,b,mul_le_mul_of_nonneg_right small (norm_nonneg (T j j)),
    mul_le_mul_of_nonneg_right small (norm_nonneg (T k j))]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.Flat.entry
#print axioms CQC.Cover.Columns.sum_at
#print axioms CQC.Cover.Columns.single
#print axioms CQC.Cover.Columns.side
#print axioms CQC.Cover.Columns.center
#print axioms CQC.Cover.Columns.corner
