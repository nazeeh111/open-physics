import CQC.CoverQubitLaw
import CQC.CoverProjected

/-! An unconditional two-coordinate lower bound for the physical information gap. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Hidden CQC.Hidden.Spectral CQC.Hidden.Weights
open CQC.Cover.Boundary
variable {Q R : Setting} {M : Mat AB}

theorem mutual_binary {S : Setting} {x : ℝ} {p u : B → ℝ}
    (h : Function.swap (bornTable S M) = binary p u)
    (hp : ∑ j, p j = 1) (he : ∑ j, p j*u j = x) :
    Real.log 2 * mutualBits (bornTable S M) = single p u x := by
  rw [← information_swap,h,mutualBits,mul_div_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',table_information hp he]

theorem column_variance (hp : unbiased Q.first R.first) (hs : State M) :
    (∑ j, (columns Q R hp hs).p j * (columns Q R hp hs).u j ^ 2)
      - bias (redA M) Q.first ^ 2 = variance (bornTable Q M) := by
  rw [variance,born_mean]
  refine congrArg (· - _) (sum_congr rfl (fun j _ => ?_))
  change mass (condA Q.second M j) * meanOf (condA Q.second M j) (axis Q.first) ^ 2 =
    column (bornTable Q M 0 j) (bornTable Q M 1 j)
  rw [mass_cond,mean_cond,secondMarg,Fin.sum_univ_two,scoreAt,column,div_pow]
  by_cases e : bornTable Q M 0 j + bornTable Q M 1 j = 0
  · rw [e,zero_mul,div_zero]
  field_simp
  ring

theorem crossed_bound_physical (Q R : Setting) (hs : State M) :
    tritLabel Q.second M - mutualBits (bornTable Q M) -
      mutualBits (bornTable (opposite R Q) M) ≤ defect Q R M := by
  have h := labels_gap (opposite R Q) hs.1
  simp only [opposite] at h ⊢
  unfold defect
  linarith only [h,(qubit_measurement R hs.1).1]

/-- No positivity of a column mass or of an eigenvalue is presumed. -/
theorem surface_bound (hp : unbiased Q.first R.first) (hs : State M) :
    let L := columns Q R hp hs
    (∑ i, L.p i * Support.surface (L.u i) (L.v i)) -
      Support.surface (bias (redA M) Q.first) (bias (redA M) R.first) ≤
        Real.log 2 * defect Q R M := by
  let L := columns Q R hp hs
  have h := mul_le_mul_of_nonneg_left (crossed_bound_physical Q R hs)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  rw [mul_sub,mul_sub,trit_info hp hs,
    mutual_binary (table_matched hp hs) L.mass L.first,
    mutual_binary (table_crossed hp hs) L.mass L.second] at h
  exact (Support.planar_gap L).trans h

end CQC.Cover.Physical
