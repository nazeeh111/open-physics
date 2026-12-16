import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact dyadic argument for "Infrared tests for angular differences of scalar pairs".
Take c n = C(t 2^n) / C(0), K = K₀ t^σ, r = 2^σ.
A positive weight w below energy E supplies the lower bound with z = exp(-t E).
The transfer representation and the upper estimate are separate hypotheses.
-/

namespace InfraredDoubling

theorem iterate (c : ℕ → ℝ) (K r : ℝ)
    (hc : ∀ n, 0 ≤ c n) (hK : 0 < K) (hr : 1 ≤ r)
    (step : ∀ n, c (n+1) ≤ K * r^n * (c n)^2) (n : ℕ) :
    K * r * r^n * c n ≤ (K * r * c 0) ^ (2^n : ℕ) := by
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      K * r * r^(n+1) * c (n+1) ≤
          K * r * r^(n+1) * (K * r^n * (c n)^2) :=
        mul_le_mul_of_nonneg_left (step n) (by positivity)
      _ = (K * r * r^n * c n)^2 := by rw [pow_succ]; ring
      _ ≤ ((K * r * c 0) ^ (2^n : ℕ))^2 := by
        have hn := hc n
        exact pow_le_pow_left₀ (by positivity) ih 2
      _ = (K * r * c 0) ^ (2^(n+1) : ℕ) := by
        rw [pow_succ (2 : ℕ) n, pow_mul]

/-- Every lower spectral packet imposes the sharp dyadic one-lag constraint. -/
theorem packet (c : ℕ → ℝ) (K r w z : ℝ)
    (hc : ∀ n, 0 ≤ c n) (hK : 0 < K) (hr : 1 ≤ r)
    (step : ∀ n, c (n+1) ≤ K * r^n * (c n)^2)
    (hw : 0 < w) (hz : 0 < z) (lower : ∀ n, w * z^(2^n : ℕ) ≤ c n) :
    z ≤ K * r * c 0 := by
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hc0 := hc 0
  by_contra! h
  have h1 : K * r * c 0 / z < 1 := (div_lt_one hz).mpr h
  have h0 : 0 ≤ K * r * c 0 / z := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < K * r * w by positivity) h1
  have hpow : n ≤ (2^n : ℕ) := (Nat.lt_two_pow_self (n := n)).le
  have hup : (K * r * c 0 / z) ^ (2^n : ℕ) < K * r * w :=
    lt_of_le_of_lt (pow_le_pow_of_le_one h0 h1.le hpow) hn
  rw [div_pow] at hup
  have hu := (div_lt_iff₀ (pow_pos hz (2^n : ℕ))).mp hup
  apply (not_lt_of_ge (iterate c K r hc hK hr step n))
  refine lt_of_lt_of_le hu ?_
  calc
    K * r * w * z^(2^n : ℕ) = K * r * (w * z^(2^n : ℕ)) := by ring
    _ ≤ K * r * c n := mul_le_mul_of_nonneg_left (lower n) (by positivity)
    _ ≤ K * r * r^n * c n :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)) (hc n)

/-- With spectral weights arbitrarily close to energy zero, the normalized
correlation at the starting lag cannot beat the dyadic prefactor. -/
theorem no_small_start (c : ℕ → ℝ) (K r : ℝ)
    (hc : ∀ n, 0 ≤ c n) (hK : 0 < K) (hr : 1 ≤ r)
    (step : ∀ n, c (n+1) ≤ K * r^n * (c n)^2)
    (tail : ∀ z : ℝ, 0 < z → z < 1 → ∃ w > 0, ∀ n, w * z^(2^n : ℕ) ≤ c n) :
    1 ≤ K * r * c 0 := by
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hc0 := hc 0
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := exists_between h
  have hpos : 0 < z := lt_of_le_of_lt (by positivity) hz
  obtain ⟨w, hw, hl⟩ := tail z hpos hz'
  exact (not_lt_of_ge (packet c K r w z hc hK hr step hw hpos hl)) hz

#print axioms iterate
#print axioms packet
#print axioms no_small_start

end InfraredDoubling

