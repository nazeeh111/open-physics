import CQC.RigidModulus
import CQC.RigidTransport

/-! An all-rank estimate on the product of the two measured
variances. The proof uses the actual mutually unbiased frames.
There is no hypothesis concerning the rectangle archive. -/
noncomputable section
namespace CQC.Cover.Columns
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch
open CQC.Cover.Physical.Bloch.Near CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2600000

theorem finish {q S a b : ℝ} (hs : 0 ≤ S) (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hb : b ≤ 4*q^2)
    (h : q^2*a ≤ 3*(12*(20*Real.sqrt S)+33*q*(3*Real.sqrt S))^2) :
    a*b ≤ 1200^2*S := by
  have r := Real.sqrt_nonneg S
  have e : 12*(20*Real.sqrt S)+33*q*(3*Real.sqrt S) ≤ 339*Real.sqrt S := by
    linarith only [mul_le_mul_of_nonneg_right hq' r]
  have f := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow 339,Real.sq_sqrt hs] at f
  linarith only [mul_le_mul_of_nonneg_left hb ha,h,f,hs]

variable {Q R : Setting} {M : Mat AB}

theorem interior (hp : paired Q R) (hi : Interior M)
    (hz : largeMean Q R M ≤ 1/5) :
    Boundary.variance (bornTable Q M)*Boundary.variance (bornTable R M) ≤
      1200^2 * total Q R M := by
  have s : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  obtain ⟨hx,hy⟩ := max_le_iff.mp hz
  obtain ⟨hc,ha⟩ := transformed hp.1 hi hx hy
  have hv := flat_frame hp.2 s
  have h := Columns.variance hv hc ha (normalized Q s)
  rw [spread_eq Q s] at h
  have v := variance_nonnegative (born_nonnegative Q s.1)
    (by rw [born_total,s.2,Complex.one_re])
  exact finish (total_bounds hp.1 hi hx hy).1 v hv.q0 (small_radius hp.2 hi hy)
    (variance_radius hp.2 s) h

theorem closed (hp : paired Q R) (s : State M)
    (hz : largeMean Q R M ≤ 1/5) :
    Boundary.variance (bornTable Q M)*Boundary.variance (bornTable R M) ≤
      1200^2 * total Q R M := by
  refine le_of_tendsto_of_tendsto' ((path_variance Q s).mul (path_variance R s))
    ((((path_defect Q R s).const_mul (Real.log 2)).add
      (path_reserve Q R s)).const_mul (1200^2)) ?_
  intro n
  exact interior hp (path_full s n) ((Application.Upper.path_le Q R M n).trans hz)

theorem fair (hp : paired Q R) (s : State M)
    (hx : mean (bornTable Q M) = 0) (hz : mean (bornTable R M) = 0) :
    1/1440000 * (Boundary.variance (bornTable Q M)*Boundary.variance (bornTable R M)) ≤
      Real.log 2 * defect Q R M := by
  have h := closed hp s (by rw [largeMean,hx,hz];norm_num)
  simp only [total,reserve,hx,hz] at h
  linarith only [h]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.finish
#print axioms CQC.Cover.Columns.interior
#print axioms CQC.Cover.Columns.closed
#print axioms CQC.Cover.Columns.fair
