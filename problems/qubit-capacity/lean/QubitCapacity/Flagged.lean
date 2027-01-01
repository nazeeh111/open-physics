import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar identities for the flagged lift

The dimension is a real parameter here, so the identities apply in
particular to every integer dimension at least two. The operator
construction and its interpretation as a channel are in the paper.
-/

noncomputable section
namespace QubitCapacity.Flagged

def t0 (d : ℝ) := (d+2)/(2*(d+1))
def u (d t : ℝ) := (1-t)/d^2
def s (d t : ℝ) := t + u d t
def k (d t : ℝ) := 1 + (d+2)*(1-t)/(d*(d+1)*t)
def r (d t : ℝ) := 2*t/k d t - 1
def g (d t : ℝ) := k d t - 1/(d+1)
def b (d t : ℝ) := √(u d t / s d t) * (g d t + d)
def h (d t : ℝ) := u d t * (g d t + d)
def x (d t : ℝ) := 1 - r d t * k d t / s d t
def erasure (d t : ℝ) := r d t / (1 + r d t)

variable {d t : ℝ}

theorem t_pos (hd : 2 ≤ d) (ht : t0 d ≤ t) : 0 < t := by
  have hd' : 0 < d := by linarith
  exact lt_of_lt_of_le (by unfold t0; positivity) ht

theorem u_pos (hd : 2 ≤ d) (hu : t < 1) : 0 < u d t := by
  have hd' : 0 < d := by linarith
  exact div_pos (sub_pos.mpr hu) (by positivity)

theorem s_bounds (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    0 < s d t ∧ s d t < 1 := by
  refine ⟨add_pos (t_pos hd ht) (u_pos hd hu), ?_⟩
  have hsq : 1 < d^2 := by nlinarith
  have huv : u d t < 1-t := by
    apply (div_lt_iff₀ (by linarith : 0 < d^2)).mpr
    exact lt_mul_of_one_lt_right (sub_pos.mpr hu) hsq
  unfold s
  linarith

theorem one_le_k (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    1 ≤ k d t := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  have hv := sub_pos.mpr hu
  unfold k
  exact le_add_of_nonneg_right (by positivity)

theorem rk (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    r d t * k d t = 2*t - k d t := by
  have hk : 0 < k d t := lt_of_lt_of_le zero_lt_one (one_le_k hd ht hu)
  rw [r, sub_mul, div_mul_cancel₀ _ hk.ne', one_mul]

/-- The two factors give the threshold and a positive multiplier. -/
theorem threshold_factor (hd : 2 ≤ d) (ht : t0 d ≤ t) :
    2*t - k d t = (2*(d+1)*t-(d+2))*(d*t+1)/(d*(d+1)*t) := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  unfold k
  field_simp
  ring

theorem r_bounds (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    0 ≤ r d t ∧ r d t < 1 := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  have hk := one_le_k hd ht hu
  have hk' : 0 < k d t := by linarith
  constructor
  · apply nonneg_of_mul_nonneg_left _ hk'
    rw [rk hd ht hu, threshold_factor hd ht]
    have hth : 0 ≤ 2*(d+1)*t-(d+2) := by
      rw [sub_nonneg, mul_comm (2*(d+1))]
      exact (div_le_iff₀ (by positivity : 0 < 2*(d+1))).mp ht
    positivity
  · by_contra hn
    have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hk'.le
    rw [rk hd ht hu, one_mul] at hle
    linarith

/-- Above the threshold the ratio is strictly below the linear bound. -/
theorem r_strict (hd : 2 ≤ d) (ht : t0 d < t) (hu : t < 1) :
    r d t < 1 - 2*(d+1)*(1-t)/d := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht.le
  have hk' : 0 < k d t := lt_of_lt_of_le zero_lt_one (one_le_k hd ht.le hu)
  have hth : 0 < 2*(d+1)*t-(d+2) := by
    rw [sub_pos, mul_comm (2*(d+1))]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(d+1))).mp ht
  have hv := sub_pos.mpr hu
  by_contra hn
  have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hk'.le
  apply (not_lt.mpr hle)
  rw [rk hd ht.le hu, ← sub_pos]
  rw [show (1-2*(d+1)*(1-t)/d)*k d t - (2*t-k d t) =
      2*(1-t)*(2*(d+1)*t-(d+2))/(d^2*(d+1)*t) by
        unfold k
        field_simp
        ring]
  positivity

theorem eigenvalue (hd : 2 ≤ d) (ht : t0 d ≤ t) :
    t*(d+1)*(d+2) + (1-t)*(d+2)^2/d = t*k d t*(d+1)*(d+2) := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  unfold k
  field_simp
  ring

theorem h_eq (hd : 2 ≤ d) (ht : t0 d ≤ t) :
    h d t = s d t * (k d t - 1) := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  unfold h s g k u
  field_simp
  ring

theorem b_sq (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    b d t ^ 2 = u d t / s d t * (g d t + d)^2 := by
  rw [b, mul_pow, Real.sq_sqrt (div_pos (u_pos hd hu) (s_bounds hd ht hu).1).le]

theorem marginal (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    2*h d t + u d t*(d^2-2)*g d t = t - r d t*k d t := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  rw [rk hd ht hu]
  unfold h g k u
  field_simp
  ring

theorem normalization (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    s d t*x d t + 1 - s d t = 1 - r d t*k d t := by
  have hs := (s_bounds hd ht hu).1
  unfold x
  field_simp
  ring

theorem mixed (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    h d t*(x d t + 1) + u d t*(d^2-2)*g d t + r d t*k d t^2 = t := by
  have hs := (s_bounds hd ht hu).1
  have hh : h d t*(x d t + 1) = 2*h d t - r d t*k d t*(k d t-1) := by
    rw [h_eq hd ht, x]
    field_simp
    ring
  rw [hh]
  linarith only [marginal hd ht hu]

theorem b_product (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    b d t ^ 2 = (k d t - 1)*(g d t + d) := by
  have hs := (s_bounds hd ht hu).1
  rw [b_sq hd ht hu, show k d t - 1 = h d t / s d t by
    rw [h_eq hd ht, mul_div_cancel_left₀ _ hs.ne']]
  unfold h
  ring

set_option maxHeartbeats 800000 in
theorem diagonal (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    2*h d t*g d t + u d t*(b d t^2 + (d^2-3)*g d t^2) + r d t*k d t^2 = t := by
  have hd' : 0 < d := by linarith
  have ht' := t_pos hd ht
  rw [b_product hd ht hu, show r d t*k d t^2 = r d t*k d t*k d t by ring, rk hd ht hu]
  unfold h g k u
  field_simp
  ring

theorem complement (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    s d t*b d t^2 - 2*h d t*g d t + u d t*g d t^2 = 1-t := by
  have hd' : 0 < d := by linarith
  have hs := (s_bounds hd ht hu).1
  rw [b_sq hd ht hu]
  unfold h u
  field_simp
  ring

theorem slack (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    1 - s d t*x d t^2 - (1-s d t) - r d t*k d t^2 =
      (r d t*k d t/s d t)*(2*u d t + k d t*(1-s d t)) := by
  have hs := (s_bounds hd ht hu).1
  rw [x, show r d t*k d t^2 = r d t*k d t*k d t by ring, rk hd ht hu]
  field_simp
  unfold s
  ring

theorem slack_nonneg (hd : 2 ≤ d) (ht : t0 d ≤ t) (hu : t < 1) :
    0 ≤ 1 - s d t*x d t^2 - (1-s d t) - r d t*k d t^2 := by
  rw [slack hd ht hu]
  obtain ⟨hs, hs'⟩ := s_bounds hd ht hu
  have hc := sub_pos.mpr hs'
  have hk : 0 < k d t := lt_of_lt_of_le zero_lt_one (one_le_k hd ht hu)
  have hr := (r_bounds hd ht hu).1
  have hv := u_pos hd hu
  positivity

theorem target : erasure 2 (10127/15000) = 2238629/102556129 := by
  norm_num [erasure, r, k]

theorem four_fifths : erasure 2 (4/5) = 13/48 := by
  norm_num [erasure, r, k]

end QubitCapacity.Flagged
