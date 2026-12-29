import CQC.RigidMatrix

/-! From a constant diagonal and equal off-diagonal moduli to
the variance of three scores with arbitrary centered weights. -/
noncomputable section
namespace CQC.Cover.Columns
open Finset
set_option maxHeartbeats 1500000

theorem other_two {a b c t q : ℝ} (h : a+(b+c) = 3*t)
    (e : a^2+(b^2+c^2) = 3*t^2+6*q^2) :
    (a-t)^2 ≤ 4*q^2 := by
  have s : b+c=3*t-a := by linarith only [h]
  have f := congrArg (fun x : ℝ => x^2) s
  dsimp only at f
  linarith only [f,e,sq_nonneg (b-c)]

theorem single_range {a : Fin 3 → ℝ} {t q : ℝ}
    (h : ∑ i, a i = 3*t) (e : ∑ i, a i^2 = 3*t^2+6*q^2) (i : Fin 3) :
    (a i-t)^2 ≤ 4*q^2 := by
  rw [Fin.sum_univ_three,add_assoc] at h e
  fin_cases i
  · exact other_two (b := a 1) (c := a 2) h e
  · exact other_two (b := a 0) (c := a 2) (by change a 1 + _ = _; linarith only [h])
      (by change a 1 ^ 2 + _ = _; linarith only [e])
  exact other_two (b := a 0) (c := a 1) (by change a 2 + _ = _; linarith only [h])
    (by change a 2 ^ 2 + _ = _; linarith only [e])

theorem shift_moment (T : M3) (a : Fin 3 → ℝ)
    (h : ∑ i, mass T i = 1) (hz : ∑ i, mass T i*a i = 0) (t : ℝ) :
    ∑ i, mass T i*(a i-t)^2 = (∑ i, mass T i*a i^2) + t^2 := by
  calc
    _ = ∑ i, (mass T i*a i^2 - (mass T i*a i)*(2*t)+mass T i*t^2) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hz,h];ring

theorem mean_control {a : Fin 3 → ℝ} {t q : ℝ} {T : M3}
    (h : ∑ i, a i = 3*t) (e : ∑ i, a i^2 = 3*t^2+6*q^2)
    (hn : ∑ i, mass T i = 1) (hz : ∑ i, mass T i*a i = 0) :
    (∑ i, mass T i*a i^2) + t^2 ≤ 4*q^2 := by
  have le := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (single_range h e i) (mass_nonneg T i)
  rw [shift_moment T a hn hz,← sum_mul,hn,one_mul] at le
  exact le

theorem diagonal_bound {a : Fin 3 → ℝ} {t q : ℝ} {T : M3} (hq : 0 ≤ q)
    (h : ∑ i, a i = 3*t) (e : ∑ i, a i^2 = 3*t^2+6*q^2)
    (hn : ∑ i, mass T i = 1) (hz : ∑ i, mass T i*a i = 0) :
    |t| ≤ 2*q := by
  have nn : 0 ≤ ∑ i, mass T i*a i^2 :=
    sum_nonneg fun i _ => mul_nonneg (mass_nonneg T i) (sq_nonneg _)
  have s : |t|^2 ≤ (2*q)^2 := by
    rw [sq_abs]
    linarith only [mean_control h e hn hz,nn]
  exact le_of_sq_le_sq s (by positivity)

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.other_two
#print axioms CQC.Cover.Columns.single_range
#print axioms CQC.Cover.Columns.shift_moment
#print axioms CQC.Cover.Columns.mean_control
#print axioms CQC.Cover.Columns.diagonal_bound
