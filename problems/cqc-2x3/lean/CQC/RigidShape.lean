import CQC.RigidMatrix
import CQC.CoverThree
import CQC.CentralMatrix

/-! The flat diagonal of the square fixes the three edge lengths
because the qutrit matrix is Hermitian. -/
noncomputable section
namespace CQC.Cover.Columns
open Matrix CQC.Cover.Physical CQC.CentralMatrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2000000

variable {N : M3}

theorem reverse_norm (h : N.IsHermitian) (i j : Fin 3) : ‖N j i‖ = ‖N i j‖ := by
  rw [← h.apply i j,Complex.star_def,RCLike.norm_conj]

theorem edge_norm (h : N.IsHermitian) (d : Physical.Flat N) (e : Physical.Flat (N*N))
    (i j : Fin 3) (ij : i ≠ j) : ‖N i j‖ = ‖N 0 1‖ := by
  have g := congrArg norm (three_edges d e i j ij)
  rw [norm_mul,norm_mul,reverse_norm h i j, reverse_norm h 0 1,← sq,← sq] at g
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp g

theorem diagonal_real (h : N.IsHermitian) (i : Fin 3) :
    ((N i i).re : ℂ) = N i i := by
  have e := congrArg Complex.im (h.apply i i)
  simp only [Complex.star_def,Complex.conj_im] at e
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith only [e]

theorem diagonal_sum (d : Physical.Flat N) : (trace N).re = 3*(N 0 0).re := by
  rw [trace,Fin.sum_univ_three]
  simp only [diag_apply,d 1 0,d 2 0,Complex.add_re]
  ring

theorem off_sum (h : N.IsHermitian) (d : Physical.Flat N) (e : Physical.Flat (N*N)) :
    hs N = 3*(N 0 0).re^2 + 6*‖N 0 1‖^2 := by
  have g : ‖N 0 0‖^2 = (N 0 0).re^2 := by
    calc
      _ = ‖((N 0 0).re : ℂ)‖^2 := by rw [diagonal_real h]
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hs_columns]
  simp only [Fin.sum_univ_three,d 1 0,d 2 0,
    edge_norm h d e 1 0 (by decide),edge_norm h d e 2 0 (by decide),
    edge_norm h d e 0 2 (by decide),edge_norm h d e 1 2 (by decide),
    edge_norm h d e 2 1 (by decide),g]
  ring

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.reverse_norm
#print axioms CQC.Cover.Columns.edge_norm
#print axioms CQC.Cover.Columns.diagonal_real
#print axioms CQC.Cover.Columns.diagonal_sum
#print axioms CQC.Cover.Columns.off_sum
