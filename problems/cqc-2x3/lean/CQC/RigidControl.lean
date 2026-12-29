import CQC.RigidRows

/-! Bound one of the two columns for each pair of eigenvalues.
All scalar inequalities are written without division by a gap,
so tied scores and zero q are included. -/
noncomputable section
namespace CQC.Cover.Columns
set_option maxHeartbeats 1600000

structure EntryBounds (a : Fin 3 → ℝ) (V T : M3) (e d : ℝ) : Prop where
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  plus : ∀ i j, |a i+a j| * ‖(V*T) j i‖ ≤ e
  minus : ∀ i j, |a i-a j| * ‖T j i‖ ≤ d

variable {a : Fin 3 → ℝ} {V T : M3} {e d q h : ℝ} {i j k : Fin 3}

theorem ordered (hv : Flat V q h) (hc : EntryBounds a V T e d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hk : |a i-a j| ≤ 2*|a i-a k|) :
    |a i-a j| * q * size T i ≤ 6*e + 9*(q*d) ∨
    |a i-a j| * q * size T j ≤ 6*e + 9*(q*d) := by
  have g := abs_nonneg (a i-a j)
  have lo : |a i-a j| * (‖T j i‖+‖T k i‖) ≤ 3*d := by
    linarith only [hc.minus i j, hc.minus i k,
      mul_le_mul_of_nonneg_right hk (norm_nonneg (T k i))]
  have lo' := mul_le_mul_of_nonneg_left lo hv.q0
  have hi : |a i-a j| * ‖T i j‖ ≤ d := by rw [abs_sub_comm]; exact hc.minus j i
  have h₄ := hc.plus j k
  rw [add_comm (a j) (a k)] at h₄
  refine price (q := q) (h := h) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (mul_nonneg hv.q0 hc.d0) hc.e0
    (hc.plus i j) (hc.plus i k) (hc.plus i i) (hc.plus j j) h₄ ?_ ?_ ?_ ?_
  · linarith only [lo',mul_le_mul_of_nonneg_left (side hv T j ij ik jk ij.symm) g]
  · linarith only [lo',mul_le_mul_of_nonneg_left (side hv T k ij ik jk ik.symm) g]
  · intro large
    linarith only [lo',mul_le_mul_of_nonneg_left (center hv T ij ik jk large) g]
  intro small
  linarith only [mul_le_mul_of_nonneg_left (corner hv T ij ik jk small) g,
    mul_le_mul_of_nonneg_left hi hv.q0]

theorem pair (hv : Flat V q h) (hc : EntryBounds a V T e d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    |a i-a j| * q * size T i ≤ 6*e + 9*(q*d) ∨
    |a i-a j| * q * size T j ≤ 6*e + 9*(q*d) := by
  by_cases he : |a i-a j| ≤ 2*|a i-a k|
  · exact ordered hv hc ij ik jk he
  have ht : |a j-a i| ≤ 2*|a j-a k| := by
    have t := abs_sub (a i-a k) (a j-a k)
    rw [show a i-a k-(a j-a k)=a i-a j by ring] at t
    rw [abs_sub_comm]
    linarith only [he,t]
  rw [abs_sub_comm, or_comm]
  exact ordered hv hc ij.symm jk ik ht

theorem size_nonneg (T : M3) (i : Fin 3) : 0 ≤ size T i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

def mass (T : M3) (i : Fin 3) := ∑ j, ‖T j i‖^2

theorem mass_nonneg (T : M3) (i : Fin 3) : 0 ≤ mass T i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_le (T : M3) (i : Fin 3) : mass T i ≤ size T i ^ 2 := by
  rw [mass,size,Fin.sum_univ_three,Fin.sum_univ_three]
  linarith only [mul_nonneg (norm_nonneg (T 0 i)) (norm_nonneg (T 1 i)),
    mul_nonneg (norm_nonneg (T 0 i)) (norm_nonneg (T 2 i)),
    mul_nonneg (norm_nonneg (T 1 i)) (norm_nonneg (T 2 i))]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.ordered
#print axioms CQC.Cover.Columns.pair
#print axioms CQC.Cover.Columns.size_nonneg
#print axioms CQC.Cover.Columns.mass_nonneg
#print axioms CQC.Cover.Columns.mass_le
