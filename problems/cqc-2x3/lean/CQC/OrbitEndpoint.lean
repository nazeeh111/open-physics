import CQC.RigidPair

/-! A real quadratic inequality for the components of a qubit effect.
It remains valid on the diameter c = -1 where a probability may vanish.
The last bound uses only the sums of the first and second moments. -/
noncomputable section
namespace CQC.Orbit
set_option maxHeartbeats 2500000

def allowance (t c s : ℝ) :=
  1-c - (2*t-t^2*(1+c))*(1-c^2-s^2)

def quadratic (t c s : ℝ) :=
  (1-t)^2 + (t^2-1)*c + (2*t+t^2/4)*c^2 + (2*t-3*t^2/4)*s^2

theorem missing {c s : ℝ} (h : c^2+s^2 ≤ 1) :
    c*(1-c^2-s^2) ≤ c+5/4*c^2+1/4*s^2 := by
  have a := sq_nonneg (c+(c^2+s^2)/2)
  have b := mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg s)) (sub_nonneg.mpr h)
  linarith only [a,b]

theorem linearize {c s : ℝ} (h : c^2+s^2 ≤ 1) (t : ℝ) :
    allowance t c s ≤ quadratic t c s := by
  unfold allowance quadratic
  linarith only [mul_le_mul_of_nonneg_left (missing h) (sq_nonneg t)]

theorem one_effect {c s : ℝ} (h : c^2+s^2 ≤ 1) (t b g : ℝ) :
    0 ≤ (1+c)*g^2 - 2*b*s*g + b^2*allowance t c s := by
  have hc : 0 ≤ 1+c := by nlinarith only [h,sq_nonneg s,sq_nonneg (c+1)]
  rcases hc.eq_or_lt with ha|ha
  · have he : c = -1 := by linarith only [ha]
    have hz : s = 0 := by nlinarith only [he,h]
    rw [he,hz,allowance]
    linarith only [sq_nonneg b]
  have a := sq_nonneg ((1+c)*g-b*s)
  have d := mul_nonneg (sq_nonneg (b*(1-t*(1+c))))
    (show 0 ≤ 1-c^2-s^2 by linarith only [h])
  apply nonneg_of_mul_nonneg_right _ ha
  unfold allowance
  linarith only [a,d]

theorem weighted_effect {c s : ℝ} (h : c^2+s^2 ≤ 1) (t b f x : ℝ) :
    2*x*((1+c)*f) + 2*b*(s*f) - x^2*(1+c) - 2*b*x*s - b^2*quadratic t c s ≤
      (1+c)*f^2 := by
  linarith only [one_effect h t b (f-x),
    mul_le_mul_of_nonneg_left (linearize h t) (sq_nonneg b)]

theorem coefficients {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ 2*t+t^2/4 ∧ 0 ≤ 2*t-3*t^2/4 := by
  constructor
  · positivity
  nlinarith only [ht,hu]

end CQC.Orbit
#print axioms CQC.Orbit.missing
#print axioms CQC.Orbit.linearize
#print axioms CQC.Orbit.one_effect
#print axioms CQC.Orbit.weighted_effect
#print axioms CQC.Orbit.coefficients
