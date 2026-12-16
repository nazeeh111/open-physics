import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimates for *Local nuclearity from periodic Wilson traces*.
These arguments check the cancellation of the ground pressure, the
large-region compression step and the passage from singular-value
counts to the sum by a geometric decomposition. The transfer, operator
approximation and mixed-vacuum arguments are analytic inputs.
-/

namespace ThermalNuclearity

open Finset

/-- Ground normalization with unequal periods. The logarithm of the
short trace cancels exactly when the rounding factor is one. -/
theorem cancel (v t lam p p0 pG w : ℝ) (h : w = t*v*(p-pG)) :
    t*v*lam*(p-p0)-w = t*v*lam*(pG-p0)+(lam-1)*w := by
  rw [h]
  ring

/-- Intersecting the first cut with k more cuts costs at most one
additional factor 1+r in the displayed interpolation error. -/
theorem slices (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (k : ℕ) (hk : 1 ≤ k) :
    (1+r)*e + r*(1+r)^k*e ≤ (1+r)^(k+1)*e := by
  have h1 : 1+r ≤ (1+r)^k := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 1+r from by linarith) hk
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 he]

/-- Quantitative passage to a compression with small loss. The entries
u are logarithms of positive normalized traces. No monotonicity is needed. -/
theorem trim_step (u : ℕ → ℝ) (J : ℕ) (hJ : 0 < J)
    (a b : ℝ) (hu : u 0 ≤ a) (hl : b ≤ u J) :
    ∃ i ∈ range J, u i - u (i+1) ≤ (a-b)/J := by
  have hj : (0 : ℝ) < J := by positivity
  have hn : (range J).Nonempty := ⟨0, mem_range.mpr hJ⟩
  have ht : ∑ i ∈ range J, (u i - u (i+1)) ≤ ∑ _i ∈ range J, (a-b)/J := by
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hj)]
    linarith
  exact exists_le_of_sum_le hn ht

/-- Lower trace power for any finite list of eigenvalues bounded by M. -/
theorem lower_power {ι : Type*} (S : Finset ι) (x : ι → ℝ) (M p : ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hm : ∀ i ∈ S, x i ≤ M)
    (hp : p ≤ 1) :
    (∑ i ∈ S, x i) * M^(p-1) ≤ ∑ i ∈ S, x i ^ p := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rcases (hx i hi).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg (le_refl _) _
  have h1 := Real.rpow_le_rpow_of_nonpos h (hm i hi) (sub_nonpos.mpr hp)
  calc
    x i * M ^ (p - 1) ≤ x i * x i ^ (p - 1) := mul_le_mul_of_nonneg_left h1 h.le
    _ = x i ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add h, Real.rpow_one]

/-- The counting exponent is strictly below one after a small loss.
Here p < 1/2 and η < 4-8p. -/
theorem exponent (p η : ℝ) (hp : 0 ≤ p) (hη : η < 4-8*p) :
    (16*p+η)/(8-η) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- Combining upper and lower trace powers gives the explicit
threshold bound on the logarithm of the dimension. -/
theorem budget (x y V A p η l : ℝ)
    (hl : 8*x-16*p*y ≤ l)
    (hu : l ≤ V*A + η*(V+x+y)) :
    (8-η)*x ≤ (16*p+η)*y + V*(A+η) := by
  nlinarith

/-- A geometric substitute for layer-cake integration. The hypothesis
only tests thresholds exp(-k), k natural. The price of this discretization
is independent of the number of singular values. -/
theorem count_to_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1)
    (q A : ℝ) (hq : q < 1)
    (hc : ∀ k : ℕ, ((S.filter fun i => Real.exp (-(k:ℝ)) ≤ x i).card : ℝ)
       ≤ Real.exp (A + k*q)) :
    (∑ i ∈ S, x i) ≤ Real.exp (A+1) / (1 - Real.exp (q-1)) := by
  classical
  let m : ι → ℕ := fun i => ⌈-Real.log (x i)⌉₊
  obtain ⟨N, hN⟩ := exists_nat_subset_range (S.image m)
  let f : ι → ℕ → ℝ := fun i k =>
    if Real.exp (-(k:ℝ)) ≤ x i then Real.exp (1-k) else 0
  have hf : ∀ i k, 0 ≤ f i k := by
    intro i k
    dsimp [f]
    split <;> positivity
  have hmajor : ∀ i ∈ S, x i ≤ ∑ k ∈ range N, f i k := by
    intro i hi
    rcases (hx i hi).1.eq_or_lt with hiz | hip
    · rw [← hiz]
      exact sum_nonneg (fun k _ => hf i k)
    have hk : m i ∈ range N := hN (mem_image_of_mem m hi)
    have hl : -(m i:ℝ) ≤ Real.log (x i) := by
      dsimp [m]
      linarith [Nat.le_ceil (-Real.log (x i))]
    have hr := Nat.ceil_lt_add_one
      (show 0 ≤ -Real.log (x i) from neg_nonneg.mpr
        (Real.log_nonpos hip.le (hx i hi).2))
    have ht : Real.exp (-(m i:ℝ)) ≤ x i := by
      exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hip)
    have hb : Real.log (x i) ≤ 1 - (m i:ℝ) := by
      dsimp [m]
      linarith
    calc
      x i ≤ f i (m i) := by
        unfold f
        rw [if_pos ht]
        exact (Real.exp_log hip).symm.trans_le (Real.exp_le_exp.mpr hb)
      _ ≤ _ := single_le_sum (f := f i) (fun k _ => hf i k) hk
  have hfib : ∀ k : ℕ, (∑ i ∈ S, f i k) ≤
      Real.exp (A+1) * Real.exp (q-1)^k := by
    intro k
    dsimp [f]
    rw [← Finset.sum_filter (s := S)
        (fun i => Real.exp (-(k:ℝ)) ≤ x i) (fun _ => Real.exp (1-(k:ℝ))),
        Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ Real.exp (A+k*q) * Real.exp (1-k) :=
        mul_le_mul_of_nonneg_right (hc k) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hb : 0 < 1 - Real.exp (q-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  calc
    (∑ i ∈ S, x i) ≤ ∑ i ∈ S, ∑ k ∈ range N, f i k := sum_le_sum hmajor
    _ = ∑ k ∈ range N, ∑ i ∈ S, f i k := Finset.sum_comm
    _ ≤ ∑ k ∈ range N, Real.exp (A+1) * Real.exp (q-1)^k :=
      sum_le_sum (fun k _ => hfib k)
    _ ≤ _ := by
      rw [← Finset.mul_sum, le_div_iff₀ hb, mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))

end ThermalNuclearity

#print axioms ThermalNuclearity.cancel
#print axioms ThermalNuclearity.slices
#print axioms ThermalNuclearity.trim_step
#print axioms ThermalNuclearity.lower_power
#print axioms ThermalNuclearity.exponent
#print axioms ThermalNuclearity.budget
#print axioms ThermalNuclearity.count_to_sum
