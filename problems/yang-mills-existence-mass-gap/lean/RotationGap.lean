import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Algebra and convergence in "A single length criterion for a spectral
gap from stress tensor correlations". The operator estimates, Ward
laws and reflection construction are hypotheses of the application.
The proofs below have no Yang–Mills-specific input.
-/
noncomputable section
namespace RotationGap
open Filter
open scoped Topology

/-- The worst normalized spacing in the right half of the split reflection. -/
theorem split_room {s p : ℝ} (hs : s ≤ 2/5)
    (hs0 : 0 ≤ s) (h : (67/100 : ℝ)^2 ≤ s^2 + p^2) :
    1 / (1-s)^2 + 1 / p^2 < (5/2 : ℝ)^2 := by
  have hp : (36/125 : ℝ) < p^2 := by nlinarith
  have ht : (3/5 : ℝ)^2 ≤ (1-s)^2 := by nlinarith
  have k := one_div_le_one_div_of_le (by norm_num : 0 < (3/5 : ℝ)^2) ht
  have j := one_div_lt_one_div_of_lt (by norm_num : 0 < (36/125 : ℝ)) hp
  linarith

/-- The scalar cutoff at which the first multiplication is contractive. -/
theorem boosted_seed {y x : ℝ} (h : y ≤ 3 * 5^8 * 12 * x)
    (hx : x ≤ 1/2^24) : y ≤ 27/32 := by
  linarith only [h,hx]

theorem euclidean_step {x y : ℝ} (h : y ≤ 3 * 5^8 * x^2) :
    3 * 5^8 * y ≤ (3 * 5^8 * x)^2 := by
  linarith only [h]

theorem euclidean_iteration (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n)
    (h0 : y 0 ≤ 27/32) (step : ∀ n, y (n+1) ≤ y n ^ 2) (n : ℕ) :
    y n ≤ (27/32 : ℝ)^(2^n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact (step n).trans (pow_le_pow_left₀ (hy n) ih 2)

/-- A short rational proof avoids the large rational power at exponent 1024. -/
theorem tenth_seed (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n)
    (h0 : y 0 ≤ 27/32) (step : ∀ n, y (n+1) ≤ y n ^ 2) :
    y 10 ≤ 1 / 2^144 := by
  have h := euclidean_iteration y hy h0 step 10
  have he : 2^10 = (5*144 + 304 : ℕ) := by norm_num
  rw [he, pow_add, pow_mul] at h
  have ht : (27/32 : ℝ)^304 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    y 10 ≤ ((27/32 : ℝ)^5)^144 * (27/32 : ℝ)^304 := h
    _ ≤ (1/2 : ℝ)^144 * 1 := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by norm_num : (27/32:ℝ)^5 ≤ 1/2) 144)
      ht (by positivity) (by positivity)
    _ = 1 / 2^144 := by rw [mul_one,div_pow,one_pow]

/-- A common version of the two energy iterations after multiplying
    the l-th compression by the reciprocal of its desired decay. -/
theorem compressed_decay (m : ℕ → ℝ) {c r A d : ℝ}
    (hc : 0 ≤ c) (hr : 1 < r) (hd : 0 ≤ d)
    (nonneg : ∀ n, 0 ≤ m n)
    (init : m 0 ≤ A * d)
    (step : ∀ n, m (n+1) ≤ c*r^n*((m n)^2+d^2/(r^n)^2))
    (small : c*(A^2+1)*d*r ≤ A) (n : ℕ) :
    m n ≤ A * d / r^n := by
  have rp : 0 < r := by linarith
  induction n with
  | zero => simpa using init
  | succ n ih =>
    have hs := pow_le_pow_left₀ (nonneg n) ih 2
    calc
      m (n+1) ≤ c*r^n*((m n)^2+d^2/(r^n)^2) := step n
      _ ≤ c*r^n*((A*d/r^n)^2+d^2/(r^n)^2) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity)
      _ = (c*(A^2+1)*d*r)*d/r^(n+1) := by
        rw [pow_succ]; field_simp; ring
      _ ≤ A*d/r^(n+1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right small hd) (by positivity)

theorem compressed_zero (m : ℕ → ℝ) {c r A d x : ℝ}
    (hc : 0 ≤ c) (hr : 1 < r) (hd : 0 ≤ d)
    (nonneg : ∀ n, 0 ≤ m n)
    (init : m 0 ≤ A * d)
    (step : ∀ n, m (n+1) ≤ c*r^n*((m n)^2+d^2/(r^n)^2))
    (small : c*(A^2+1)*d*r ≤ A)
    (hx : 0 ≤ x) (bound : ∀ n, x ≤ m n) : x = 0 := by
  have L : Tendsto (fun n : ℕ => A*d/r^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)
  exact le_antisymm (ge_of_tendsto' L (fun n => (bound n).trans
    (compressed_decay m hc hr hd nonneg init step small n))) hx

theorem compact_small {d : ℝ} (h : d ≤ 1/2^77) :
    2^63*(32^2+1)*d*2^8 ≤ 32 := by
  linarith only [h]

theorem gaussian_small {d : ℝ} (h : d ≤ 1/2^144) :
    2^119*(64^2+1)*d*2^12 ≤ 64 := by
  linarith only [h]

theorem horizontal_shift (T g : ℝ) (ht : 0 < T) :
    (g*T^2/2)^2/T^2 - (g*T^2/2)*g = -g^2*T^2/4 := by
  field_simp
  ring

theorem vertical_edge {a b r T : ℝ} (ht : 0 < T)
    (hr : 0 < r) (hb : b ≤ 2*a) (hR : 2^16*a*T^2 ≤ r) :
    2*b*r - r^2/(4096*T^2) ≤ -12*a*r := by
  have h : 16*a*r ≤ r^2/(4096*T^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hR hr.le]
  linarith only [h, mul_le_mul_of_nonneg_right hb hr.le]

#print axioms split_room
#print axioms boosted_seed
#print axioms euclidean_step
#print axioms euclidean_iteration
#print axioms tenth_seed
#print axioms compressed_decay
#print axioms compressed_zero
#print axioms compact_small
#print axioms gaussian_small
#print axioms horizontal_shift
#print axioms vertical_edge
end RotationGap
