import CQC.RigidPair

/-! The quadratic test for a qubit measurement. Here d bounds the
moment matrix of the Bloch vectors and r is the Bloch radius of
the reference state. Strict inequalities include the case r = 0. -/
noncomputable section
namespace CQC.Orbit
set_option maxHeartbeats 2400000

def tangential (r d : ℝ) :=
  2 * ((1-r)*(7-8*d) + r*(2-d)) * (15-4*r^2) -
  (1+d)*(7-8*d)*(15-9*r^2)

def determinant (r : ℝ) :=
  -225 + 22500*r - 46230*r^2 + 14100*r^3 + 18479*r^4 - 5360*r^5 - 3136*r^6

theorem determinant_positive {r : ℝ} (hr : 1/4 ≤ r) (hs : r ≤ 1) :
    0 < determinant r := by
  let a := 1-r
  let b := r-1/4
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  have hb : 0 ≤ b := sub_nonneg.mpr hr
  have share : a+b = 3/4 := by dsimp [a,b]; ring
  have cert : 729 * determinant r =
      11457008*a^6 + 78144288*a^5*b + 150330096*a^4*b^2 +
      97831936*a^3*b^3 + 12558336*a^2*b^4 + 1179648*a*b^5 + 524288*b^6 := by
    dsimp [a,b,determinant]
    ring
  have strong : 0 < 729 * determinant r := by
    rw [cert]
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by
        rw [← h, zero_add] at share
        rw [share]
        norm_num
      positivity
    · positivity
  linarith only [strong]

theorem tangential_positive {r : ℝ} (hr : 1/4 ≤ r) (hs : r ≤ 1) (d : ℝ) :
    0 < tangential r d := by
  have r2 : r^2 ≤ 1 := by nlinarith only [hr,hs]
  have h : 0 < 4*(120-72*r^2) := by linarith only [r2]
  apply pos_of_mul_pos_right _ h.le
  rw [show 4*(120-72*r^2)*tangential r d = determinant r +
       (2*(120-72*r^2)*d -225+210*r+55*r^2-56*r^3)^2 from by
       unfold tangential determinant; ring]
  exact add_pos_of_pos_of_nonneg (determinant_positive hr hs) (sq_nonneg _)

theorem plane_rate {r d : ℝ} (hd : 1/2 ≤ d) (he : d ≤ 1) :
    (1+d) * (1-r^2/3) ≤ 2 * (1-r+r*d) := by
  have v := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (1-r))
  have w := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg r)
  linarith only [v,w]

theorem radial_rate {r d : ℝ} (he : d ≤ 1) :
    (1+d) * (1-r^2) ≤ 2 * (1-r+d*r-d*r^2) := by
  have v := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (1-r))
  linarith only [v]

end CQC.Orbit
#print axioms CQC.Orbit.determinant_positive
#print axioms CQC.Orbit.tangential_positive
#print axioms CQC.Orbit.plane_rate
#print axioms CQC.Orbit.radial_rate
