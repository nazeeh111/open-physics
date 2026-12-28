import CQC.TrineBound
import CQC.PlaneCost
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! Convexity of the sharp lower bound as a function of coherence.
The endpoints are handled by continuity, without differentiating
entropy at a zero eigenvalue. -/
open CQC.Hidden CQC.MomentLift CQC.Cover Finset Set
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2500000

theorem energy_sq (r : ℝ) : energy (r^2) = 2*g r := by
  rw [energy,Real.sqrt_sq_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  rw [abs_of_nonpos hr,Plane.g_neg]

theorem floor_formula :
    floorAt = fun s => (2*g s-2*g (s/2))/3 := by
  funext s
  rw [floorAt, show s^2/4=(s/2)^2 by ring,energy_sq,energy_sq]

def speed (s : ℝ) := (2*A s-2*(A (s/2)*(1/2)))/3
def accel (s : ℝ) := (2*(1/(1-s^2))-2*((1/(1-(s/2)^2))*(1/2)*(1/2)))/3

theorem deriv_floor {s : ℝ} (h : s^2 < 1) :
    HasDerivAt floorAt (speed s) s := by
  have hu : HasDerivAt (fun r : ℝ => r/2) (1/2) s := (hasDerivAt_id' s).div_const 2
  have hv := (deriv_g (show (s/2)^2<1 by nlinarith)).comp s hu
  rw [floor_formula]
  exact (((deriv_g h).const_mul 2).sub (hv.const_mul 2)).div_const 3

theorem deriv_speed {s : ℝ} (h : s^2 < 1) :
    HasDerivAt speed (accel s) s := by
  have hu : HasDerivAt (fun r : ℝ => r/2) (1/2) s := (hasDerivAt_id' s).div_const 2
  have hv := (signed_deriv (show (s/2)^2<1 by nlinarith)).comp s hu
  exact (((signed_deriv h).const_mul 2).sub ((hv.mul_const (1/2)).const_mul 2)).div_const 3

theorem convex_floor : ConvexOn ℝ (Icc (0:ℝ) 1) floorAt := by
  have i {x : ℝ} (h : x ∈ interior (Icc (0:ℝ) 1)) : x^2<1 := by
    rw [interior_Icc] at h
    nlinarith [h.1,h.2]
  have cont : Continuous floorAt := by
    have he := energy_all
    unfold floorAt
    fun_prop
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := speed) (f'' := accel)
    (convex_Icc 0 1) cont.continuousOn
  · exact fun _ h => (deriv_floor (i h)).hasDerivWithinAt
  · exact fun _ h => (deriv_speed (i h)).hasDerivWithinAt
  intro s h
  have p : 0 < 1-s^2 := sub_pos.mpr (i h)
  have q : 0 < 1-(s/2)^2 := by nlinarith
  have r : 1/(1-(s/2)^2) ≤ 1/(1-s^2) :=
    one_div_le_one_div_of_le p (by nlinarith [sq_nonneg s])
  unfold accel
  linarith only [r,show 0 < 1/(1-s^2) from one_div_pos.mpr p]

theorem floor_nonneg {s : ℝ} (h : s ∈ Icc (0:ℝ) 1) : 0 ≤ floorAt s := by
  rw [floor_formula]
  have p := Plane.g_increases (show 0 ≤ s/2 by linarith [h.1])
    (show s/2 ≤ s by linarith [h.1]) h.2
  linarith only [p]

theorem average_floor {K : Type*} [Fintype K] {w s : K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) (hr : ∀ i, s i ∈ Icc (0:ℝ) 1) :
    floorAt (∑ i, w i*s i) ≤ ∑ i, w i*floorAt (s i) :=
  convex_floor.map_sum_le (fun i _ => hw i) hs (fun i _ => hr i)

#print axioms floor_formula
#print axioms convex_floor
#print axioms floor_nonneg
#print axioms average_floor
end CQC.Trine
