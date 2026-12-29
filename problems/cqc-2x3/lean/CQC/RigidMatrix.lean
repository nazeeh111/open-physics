import CQC.RigidVariance

/-! The two entrywise hypotheses follow from one commutator
and one anticommutator. T need not be Hermitian. -/
noncomputable section
namespace CQC.Cover.Columns
open Finset
set_option maxHeartbeats 1800000

def score (a : Fin 3 → ℝ) : M3 := Matrix.diagonal fun i => (a i : ℂ)

def comm (a : Fin 3 → ℝ) (T : M3) : M3 := score a * T - T * score a

def anti (a : Fin 3 → ℝ) (V : M3) : M3 := score a * V + V * score a

theorem comm_entry (a : Fin 3 → ℝ) (T : M3) (i j : Fin 3) :
    |a i-a j| * ‖T j i‖ = ‖comm a T j i‖ := by
  have r : comm a T j i = ((a j-a i : ℝ) : ℂ)*T j i := by
    simp only [comm,score,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    push_cast
    ring
  rw [r,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

theorem anti_entry (a : Fin 3 → ℝ) (T : M3) (i j : Fin 3) :
    |a i+a j| * ‖T j i‖ = ‖anti a T j i‖ := by
  have r : anti a T j i = ((a i+a j : ℝ) : ℂ)*T j i := by
    simp only [anti,score,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    push_cast
    ring
  rw [r,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem identity (a : Fin 3 → ℝ) (V T : M3) :
    anti a (V*T) = anti a V * T - V * comm a T := by
  simp only [anti,comm,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

variable {a : Fin 3 → ℝ} {V T : M3} {p d q h : ℝ}

theorem Flat.row (hv : Flat V q h) (i : Fin 3) :
    ∑ j, ‖V i j‖ ≤ 4*q := by
  have r (j : Fin 3) : ‖V i j‖ = q + if i=j then h-q else 0 := by
    by_cases e : i=j
    · subst j
      rw [hv.diag,if_pos rfl]
      ring
    rw [hv.off _ _ e,if_neg e,add_zero]
  simp only [r,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,sum_ite_eq,mem_univ,if_true]
  linarith only [hv.small]

theorem Flat.mul_entry (hv : Flat V q h) (hd : 0 ≤ d)
    (hc : ∀ i j, ‖T i j‖ ≤ d) (i j : Fin 3) : ‖(V*T) i j‖ ≤ 4*q*d := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ k, ‖V i k‖*d) (sum_le_sum fun k _ => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc k j) (norm_nonneg _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hv.row i) hd

theorem from_operators (hv : Flat V q h)
    (hc : ∀ i j, ‖comm a T i j‖ ≤ d)
    (ha : ∀ i j, ‖(anti a V * T) i j‖ ≤ 2*p) :
    EntryBounds a V T (2*p+4*q*d) d := by
  have hd := (norm_nonneg _).trans (hc 0 0)
  have hp := (norm_nonneg _).trans (ha 0 0)
  refine ⟨hd,add_nonneg hp (mul_nonneg (mul_nonneg (by norm_num) hv.q0) hd),?_,?_⟩
  · intro i j
    rw [anti_entry,identity,Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (ha j i) (hv.mul_entry hd hc j i))
  intro i j
  rw [comm_entry]
  exact hc j i

theorem variance (hv : Flat V q h)
    (hc : ∀ i j, ‖comm a T i j‖ ≤ d)
    (ha : ∀ i j, ‖(anti a V * T) i j‖ ≤ 2*p)
    (hn : ∑ i, mass T i = 1) :
    q^2 * spread T a ≤ 3 * (12*p + 33*q*d)^2 := by
  have k := three hv (from_operators hv hc ha) hn
  rwa [show 6*(2*p+4*q*d) + 9*(q*d) = 12*p+33*q*d by ring] at k

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.comm_entry
#print axioms CQC.Cover.Columns.anti_entry
#print axioms CQC.Cover.Columns.identity
#print axioms CQC.Cover.Columns.Flat.row
#print axioms CQC.Cover.Columns.Flat.mul_entry
#print axioms CQC.Cover.Columns.from_operators
#print axioms CQC.Cover.Columns.variance
