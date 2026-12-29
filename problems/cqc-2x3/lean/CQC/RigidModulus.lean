import CQC.RigidFrames
import CQC.RigidShape
import CQC.RigidSpread

/-! Read the qutrit score in the other measurement frame. Its diagonal and its edge modulus are
controlled by a centered classical law, even with ties. -/
noncomputable section
namespace CQC.Cover.Columns
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch
open CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary CQC.CentralMatrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2500000

def rotated (Q R : Setting) (M : Mat AB) : M3 :=
  coordinates Q.second (centeredScore R M)

def radius (Q R : Setting) (M : Mat AB) := ‖rotated Q R M 0 1‖
def level (Q R : Setting) (M : Mat AB) := (rotated Q R M 0 0).re

variable {Q R : Setting} {M : Mat AB}

theorem geometry (h : unbiased Q.second R.second) (M : Mat AB) :
    (rotated Q R M).IsHermitian ∧ Physical.Flat (rotated Q R M) ∧
      Physical.Flat (rotated Q R M * rotated Q R M) :=
  ⟨view_hermitian (resolve R M) Q.second,view_flat (resolve R M) h,
    view_square_flat (resolve R M) h⟩

theorem trace_score (R : Setting) (M : Mat AB) :
    (trace (centeredScore R M)).re = ∑ j, Bloch.center R M j := by
  rw [← trace_coordinates R.second,
    show coordinates R.second (centeredScore R M) = diagR (Bloch.center R M)
      from resolve R M,trace,Complex.re_sum]
  simp [diagR]

theorem trace_scores_sq (R : Setting) (M : Mat AB) :
    hs (centeredScore R M) = ∑ i, Bloch.center R M i ^ 2 := by
  rw [hs,(centered_star R M).eq]
  have h := score_trace R M
  unfold normTrace at h
  linarith only [h]

theorem first_flat (h : unbiased Q.second R.second) (M : Mat AB) :
    ∑ j, Bloch.center R M j = 3*level Q R M := by
  rw [← trace_score,← trace_coordinates Q.second]
  exact diagonal_sum (geometry h M).2.1

theorem second_flat (h : unbiased Q.second R.second) (M : Mat AB) :
    ∑ j, Bloch.center R M j ^ 2 = 3*level Q R M ^ 2+6*radius Q R M ^ 2 := by
  obtain ⟨e,f,g⟩ := geometry h M
  rw [← trace_scores_sq,← hs_in Q.second]
  exact off_sum e f g

theorem flat_frame (h : unbiased Q.second R.second) (s : State M) :
    Columns.Flat (rotated Q R M) (radius Q R M) |level Q R M| := by
  obtain ⟨e,f,g⟩ := geometry h M
  have hq : 0 ≤ radius Q R M := norm_nonneg _
  refine ⟨hq,diagonal_bound hq (first_flat h M) (second_flat h M)
    (normalized R s) (centered R s),?_,edge_norm e f g⟩
  intro i
  rw [f i 0,level,← Real.norm_eq_abs,← Complex.norm_real,diagonal_real e]

theorem small_radius (h : unbiased Q.second R.second)
    (hi : Interior M) (hz : |mean (bornTable R M)| ≤ 1/5) :
    radius Q R M ≤ 1 := by
  have r := score_trace_bound R hi hz
  rw [score_trace,second_flat h M] at r
  have e : radius Q R M ^ 2 ≤ (1:ℝ)^2 := by
    linarith only [r,sq_nonneg (level Q R M)]
  exact le_of_sq_le_sq e zero_le_one

theorem variance_radius (h : unbiased Q.second R.second) (s : State M) :
    Boundary.variance (bornTable R M) ≤ 4*radius Q R M ^ 2 := by
  have e := mean_control (first_flat h M) (second_flat h M) (normalized R s) (centered R s)
  rw [second R s] at e
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans e

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.geometry
#print axioms CQC.Cover.Columns.trace_score
#print axioms CQC.Cover.Columns.trace_scores_sq
#print axioms CQC.Cover.Columns.first_flat
#print axioms CQC.Cover.Columns.second_flat
#print axioms CQC.Cover.Columns.flat_frame
#print axioms CQC.Cover.Columns.small_radius
#print axioms CQC.Cover.Columns.variance_radius
