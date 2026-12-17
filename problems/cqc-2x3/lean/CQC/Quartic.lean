import CQC.Radial

/-! The last scalar estimate in the fourth variation at a product.
The argument is a sum of squares with a Bernstein remainder.
The normalizations of the two nonzero scores are absorbed into p, q, v. -/

noncomputable section
namespace CQC

def var (t : ℝ) : ℝ := t * (1-t)
def cov (t : ℝ) : ℝ := t * (1/3-t)

def psi (t p q v : ℝ) : ℝ :=
  var t * (p^2+q^2) + 4 * cov t * p * q +
  2*v*(p+q)*(1-2*t)*cov t +
  v^2 * ((var t)^2 + (1-2*t)^2 * cov t - t/9)

def remainder (t : ℝ) : ℝ := 4 - 23*t + 55*t^2 - 68*t^3 + 36*t^4

theorem bernstein_remainder {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    0 ≤ remainder t := by
  have ht2 : 0 ≤ 1 - 2*t := by linarith
  rw [show remainder t = 4*(1-2*t)^4 + 9*t*(1-2*t)^3 +
      13*t^2*(1-2*t)^2 + 4*t^3*(1-2*t) by unfold remainder; ring]
  positivity

theorem psi_identity (t p q v : ℝ) :
    2 * (var t + 2 * cov t) * (psi t p q v - v^2 * (var t)^2 / 9) =
    (var t + 2*cov t) * (var t - 2*cov t) * (p-q)^2 +
    ((var t + 2*cov t)*(p+q) + 2*v*(1-2*t)*cov t)^2 +
    2*t^2*v^2*remainder t/27 := by
  unfold psi var cov remainder
  ring

private theorem pos_coeff {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    0 < var t + 2*cov t ∧ 0 < var t - 2*cov t := by
  unfold var cov
  constructor
  · nlinarith [mul_pos ht (show 0 < 5-9*t by linarith)]
  · nlinarith

/-- The qutrit two-score estimate at all positive repeated eigenvalues,
including the rank-two endpoint. -/
theorem psi_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (p q v : ℝ) :
    v^2 * (var t)^2 / 9 ≤ psi t p q v := by
  obtain ⟨hp,hm⟩ := pos_coeff ht ht'
  have hr := bernstein_remainder ht.le ht'
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(var t+2*cov t) by positivity)
  rw [psi_identity]
  positivity

theorem psi_strict {t p q v : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hne : p ≠ 0 ∨ q ≠ 0 ∨ v ≠ 0) : 0 < psi t p q v := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨hp,hm⟩ := pos_coeff ht ht'
    have heq : psi t p q 0 = ((var t+2*cov t)*(p+q)^2 +
        (var t-2*cov t)*(p-q)^2)/2 := by unfold psi; ring
    rw [heq]
    by_cases ha : p+q = 0
    · have hb : p-q ≠ 0 := by
        intro h
        rcases hne with h1 | h2 | h3
        · exact h1 (by linarith)
        · exact h2 (by linarith)
        · exact h3 rfl
      have hb2 := sq_pos_of_ne_zero hb
      positivity
    · have ha2 := sq_pos_of_ne_zero ha
      positivity
  · have hs : 0 < var t := mul_pos ht (by linarith)
    have hv2 := sq_pos_of_ne_zero hv
    exact lt_of_lt_of_le (by positivity) (psi_bound ht ht' p q v)

/-- The limiting constant in nats, with the factors from the Taylor coefficients. -/
theorem jet_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (p q v : ℝ) :
    (2/27 : ℝ) * (v^2 * (var t)^2 / 4) ≤ psi t p q v / 6 := by
  linarith only [psi_bound ht ht' p q v]

theorem jet_sharp (v : ℝ) :
    psi (1/2) 0 0 v / 6 = (2/27 : ℝ) * (v^2 * (var (1/2))^2 / 4) := by
  unfold psi var cov
  ring

theorem radial_obstruction :
    let f := fun u : ℝ => u^2*(3/2-u)^2/36 + u^4/864
    f 1 < f (3/4) := by norm_num

end CQC
