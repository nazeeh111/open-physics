import CQC.OrbitPrice
import CQC.OrbitDual

/-! The Fisher comparison at every interior qubit state. The radial
and tangential basis is chosen along the state and the direction.
No assumption of rank-one effects or nonzero weights is needed. -/
noncomputable section
namespace CQC.Orbit
open Finset CQC.MomentLift
set_option maxHeartbeats 2400000
variable {ι : Type*} [Fintype ι] {w c s f : ι → ℝ} {d r : ℝ}

theorem View.dual (m : View w c s d) (hd : 0 < d) (he : d ≤ 1)
    (hr : 0 ≤ r) (hs : r < 1) (hf : avg w f = 0) :
    (1+d)*((1-r^2)*first w c f ^ 2 + first w s f ^ 2/H r) ≤
      2*d*variance w c f r := by
  have hh := zero_lt_one.trans_le (basic_lower hr hs).1
  have a := mul_le_mul_of_nonneg_right (radial_rate (r := r) he) (sq_nonneg (first w c f))
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ hh).mpr (tangent_rate hr hs hd he))
    (sq_nonneg (first w s f))
  have e : (1+d)*(first w s f ^ 2/H r) = (1+d)/H r*first w s f ^ 2 := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
  rw [mul_add,e,variance]
  linarith only [a,b,mul_le_mul_of_nonneg_left (m.isotropic hd f) (sub_nonneg.mpr hs.le),
    mul_le_mul_of_nonneg_left (m.boundary hd hf) hr]

theorem View.no_moment (m : View w c s 0) (r a b : ℝ) :
    fisher w c s r a b = 0 := by
  have k := m.moment a b
  rw [zero_mul] at k
  have z : avg w (fun i => (a*c i+b*s i)^2) = 0 :=
    le_antisymm k (sum_nonneg fun i _ => mul_nonneg (m.positive i) (sq_nonneg _))
  have ez := (sum_eq_zero_iff_of_nonneg
    (f := fun i => w i * (a*c i+b*s i)^2)
    (s := univ) (fun i _ => mul_nonneg (m.positive i) (sq_nonneg _))).mp z
  unfold fisher avg
  apply sum_eq_zero
  intro i hi
  dsimp only [signal]
  rw [← mul_div_assoc, mul_comm (c i) a, mul_comm (s i) b, ez i hi,zero_div]

def entropyMetric (r a b : ℝ) := a^2/(1-r^2) + H r*b^2

theorem View.fisher_bound (m : View w c s d) (hd : 0 ≤ d) (he : d ≤ 1)
    (hr : 0 ≤ r) (hs : r < 1) (a b : ℝ) :
    (1+d)*fisher w c s r a b ≤ 2*d*entropyMetric r a b := by
  rcases hd.eq_or_lt with h|h
  · subst d
    rw [m.no_moment r]
    simp
  have hu : 0 < 1-r^2 := by nlinarith only [hr,hs]
  have hv := zero_lt_one.trans_le (basic_lower hr hs).1
  have hp : 0 ≤ entropyMetric r a b := by unfold entropyMetric; positivity
  obtain ⟨f,hf,hsig,hvar⟩ := m.represent hr hs a b
  have t := m.dual h he hr hs hf
  rw [← hvar] at t
  have z := dual_pair hu hv a b (first w c f) (first w s f)
  rw [← hsig] at z
  by_cases hk : 0 < fisher w c s r a b
  · apply le_of_mul_le_mul_right _ hk
    unfold entropyMetric at hp ⊢
    linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ 1+d by positivity),
      mul_le_mul_of_nonneg_right t hp]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hk)).trans
    (mul_nonneg (by positivity) hp)

end CQC.Orbit
#print axioms CQC.Orbit.View.dual
#print axioms CQC.Orbit.View.no_moment
#print axioms CQC.Orbit.View.fisher_bound
