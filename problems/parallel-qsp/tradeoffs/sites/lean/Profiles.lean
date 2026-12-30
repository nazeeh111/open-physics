import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

/-!
# Two rank profiles and the exact common-order bound

This is the finite model of many.tex and the last subsection
of bounds.tex. Rank and slot numbers start at zero. The two
profiles can be permuted independently and transfers at both ends are
arbitrary zero-sum integer vectors.

The proof uses a separable integer lower bound on a single charge.
A specific rotation and transfers attain that bound in every row.

For the common order, Gamma.sharp gives the optimal residue pair,
Gamma.gamma_formula computes its value, and Gamma.exact_maximum
proves sharpness over all convex mixtures of the two pure profiles.
-/

noncomputable section
namespace RankProfile

variable {k : ℕ}

/-- The indicator of the first a ranks. -/
def before (a : ℕ) (i : Fin k) : ℤ := if i.val < a then 1 else 0

theorem sum_before {a : ℕ} (ha : a ≤ k) :
    (∑ i : Fin k, before a i) = (a : ℤ) := by
  have sub : ((range k).filter fun i => i < a) = range a := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold before
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < a then (1 : ℤ) else 0) k,
      sum_boole, sub, card_range]

/-- The unscaled signed count error at rank i. -/
def deficit (a : ℕ) (i : Fin k) : ℝ := (a : ℝ) / k - (before a i : ℝ)

/-- The pure local profile at residue a. -/
def rank (a : ℕ) (i : Fin k) : ℝ :=
  max ((i.val : ℝ) / (2 * k)) (deficit a i)

/-- The cost F for any choice of the two rank orders and slot transfers. -/
def price (D U V : Fin k → ℝ) (c d s : ℝ)
    (π ρ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ) : ℝ :=
  ∑ i, max (D i - d * (ξ i : ℝ) + s * (u i : ℝ) + c * U (π i)) (V (ρ i))

theorem deficit_sum (hk : 0 < k) {a : ℕ} (ha : a ≤ k) :
    (∑ i : Fin k, deficit a i) = 0 := by
  have pos : (k : ℝ) ≠ 0 := by positivity
  simp only [deficit, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ pos, ← Int.cast_sum, sum_before ha,
    Int.cast_natCast, sub_self]

theorem deficit_range (a : ℕ) (i j : Fin k) : deficit a i - deficit a j ≤ 1 := by
  unfold deficit before
  split_ifs <;> push_cast <;> linarith

namespace Obstruction

/-- Above rank m the common profile has an additional full turn of size k. -/
def high (m : ℕ) (i : Fin k) : ℤ := 1 - before (m+1) i

/-- The integer profile in units of 1/(2k). -/
def W (m : ℕ) (i : Fin k) : ℤ :=
  if i.val ≤ m then (i.val : ℤ) else 2 * (m : ℤ) + 2

/-- For k = 2m or 2m+1, set c = 2m+2-k (either 2 or 1). -/
def residue (m c : ℕ) (i : Fin k) : ℤ :=
  if i.val ≤ m then (i.val : ℤ) - c else 0

theorem split_rank {m c : ℕ} (hc : k + c = 2*m + 2) (i : Fin k) :
    W m i = (k : ℤ) * high m i + c + residue m c i := by
  unfold W high before residue
  split_ifs <;> simp only [sub_self, mul_zero, sub_zero, mul_one] <;> omega

theorem sum_high {m : ℕ} (hm : m < k) :
    ∑ i : Fin k, high m i = (k : ℤ) - m - 1 := by
  simp only [high, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_before (show m+1 ≤ k by omega)]
  omega

theorem sum_negative {m c : ℕ} (hm : 2 ≤ m) (hmk : m < k)
    (hc : 1 ≤ c) (hc' : c ≤ 2) :
    ∑ i : Fin k, min (residue m c i) 0 = 1 - 2 * (c : ℤ) := by
  have row (i : Fin k) : min (residue m c i) 0 =
      -before 1 i - ((c : ℤ) - 1) * before 2 i := by
    unfold residue before
    split_ifs <;> simp only [mul_one, mul_zero] <;> omega
  simp only [row, sum_sub_distrib, sum_neg_distrib, ← mul_sum,
    sum_before (show 1 ≤ k by omega), sum_before (show 2 ≤ k by omega)]
  push_cast
  ring

/-- A linear minorant of a single max. Only the integrality of the turn
t is essential. An interpolation between -1 and 0 would lose the bound. -/
theorem charge {m K : ℤ} (hm : 0 ≤ m) (hk : m ≤ K) (t x y : ℤ) :
    m * (1 + t) + min x 0 + min y 0 ≤ max (m + K*t + x) y := by
  by_cases ht : 0 ≤ t
  · refine le_trans ?_ (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_right hk ht, min_le_left x 0, min_le_right y 0]
  · refine le_trans ?_ (le_max_right _ _)
    linarith only [mul_nonpos_of_nonneg_of_nonpos hm (show 1+t ≤ 0 by omega),
      min_le_right x 0, min_le_left y 0]

theorem charge_eq {m K t x y : ℤ}
    (fits : (t = 0 ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ m + x) ∨
            (t = -1 ∧ 0 ≤ x ∧ y ≤ 0 ∧ m - K + x ≤ y)) :
    max (m + K*t + x) y = m * (1 + t) + min x 0 + min y 0 := by
  rcases fits with ⟨rfl, hx, hy, h⟩ | ⟨rfl, hx, hy, h⟩
  · simp only [mul_zero, add_zero, mul_one, max_eq_left h, min_eq_left hx, min_eq_right hy]
  · simp only [mul_neg, mul_one, ← sub_eq_add_neg, max_eq_right h,
      min_eq_right hx, min_eq_left hy, sub_self, mul_zero, add_zero, zero_add]

/-- Remove the two extra full turns before applying the charge inequality. -/
def turn (m : ℕ) (n : ℤ) (i j : Fin k) : ℤ := n + high m i - high m j

def row (m : ℕ) (n : ℤ) (i j : Fin k) : ℤ :=
  max ((m : ℤ) + k*n + W m i) (W m j)

def minorant (m c : ℕ) (n : ℤ) (i j : Fin k) : ℤ :=
  (k : ℤ) * high m j + c +
    ((m : ℤ) * (1 + turn m n i j) + min (residue m c i) 0 + min (residue m c j) 0)

theorem row_split {m c : ℕ} (hc : k + c = 2*m + 2) (n : ℤ) (i j : Fin k) :
    row m n i j = (k : ℤ) * high m j + c +
       max ((m : ℤ) + k * turn m n i j + residue m c i) (residue m c j) := by
  unfold row turn
  rw [split_rank hc, split_rank hc, max_def, max_def]
  split_ifs <;> linarith

theorem row_bound {m c : ℕ} (hm : m < k) (hc : k + c = 2*m + 2)
    (n : ℤ) (i j : Fin k) : minorant m c n i j ≤ row m n i j := by
  rw [row_split hc]
  exact add_le_add le_rfl (charge (by omega) (by omega) _ _ _)

/-- The total of the lower charges does not depend on either permutation. -/
def benchmark (k m c : ℕ) : ℤ :=
  (m : ℤ)*((k : ℤ)-m) + k*((m : ℤ)+1) - 4*(c : ℤ) + 2

theorem sum_minorant {m c : ℕ} (hm : 2 ≤ m) (hmk : m < k)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (he : k + c = 2*m + 2)
    (π ρ : Equiv.Perm (Fin k)) (n : Fin k → ℤ) (hn : ∑ i, n i = -(m : ℤ)) :
    (∑ i, minorant m c (n i) (π i) (ρ i)) = benchmark k m c := by
  have ht : ∑ i, turn m (n i) (π i) (ρ i) = -(m : ℤ) := by
    simp only [turn, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp π (high m),
      Equiv.sum_comp ρ (high m), hn, add_sub_cancel_right]
  have hn' (σ : Equiv.Perm (Fin k)) :
      ∑ i, min (residue m c (σ i)) 0 = 1 - 2 * (c : ℤ) := by
    rw [Equiv.sum_comp σ (fun j => min (residue m c j) 0)]
    exact sum_negative hm hmk hc hc'
  simp only [minorant, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Equiv.sum_comp ρ (high m), ht, hn', sum_high hmk]
  unfold benchmark
  have h : (k : ℤ) + c = 2 * (m : ℤ) + 2 := by omega
  linarith only [congrArg (fun z : ℤ => (k : ℤ)*z) h]

theorem lower {m c : ℕ} (hm : 2 ≤ m) (hmk : m < k)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (he : k + c = 2*m + 2)
    (π ρ : Equiv.Perm (Fin k)) (n : Fin k → ℤ) (hn : ∑ i, n i = -(m : ℤ)) :
    benchmark k m c ≤ ∑ i, row m (n i) (π i) (ρ i) := by
  rw [← sum_minorant hm hmk hc hc' he π ρ n hn]
  exact sum_le_sum fun _ _ => row_bound hmk he _ _ _


/-- The rotation by m, expressed without modular arithmetic in the bound. -/
theorem rotate (hm : m < k) :
    ∃ ρ : Equiv.Perm (Fin k), ∀ i,
      (ρ i).val = i.val + m ∨ (ρ i).val + k = i.val + m := by
  letI : NeZero k := ⟨by omega⟩
  refine ⟨Equiv.addRight (⟨m,hm⟩ : Fin k), ?_⟩
  intro i
  change (i + (⟨m,hm⟩ : Fin k)).val = i.val + m ∨
      (i + (⟨m,hm⟩ : Fin k)).val + k = i.val + m
  rw [Fin.val_add]
  by_cases h : i.val + m < k
  · exact .inl (Nat.mod_eq_of_lt h)
  · right
    change (i.val + m) % k + k = i.val + m
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Use the negative branch on the m consecutive ranks c+1 through m+c. -/
def ticket (m c : ℕ) (i : Fin k) : ℤ := before (c+1) i - before (m+c+1) i

theorem rotation_fits {m c : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hc : 1 ≤ c) (hc' : c ≤ 2)
    (he : k + c = 2*m + 2)
    (i j : Fin k) (hr : j.val = i.val + m ∨ j.val + k = i.val + m) :
    max ((m : ℤ) + k * ticket m c i + residue m c i) (residue m c j) =
      (m : ℤ) * (1 + ticket m c i) + min (residue m c i) 0 + min (residue m c j) 0 := by
  apply charge_eq
  unfold ticket before residue
  split_ifs <;> omega

theorem attain {m c : ℕ} (hk : 5 ≤ k) (hm : 2 ≤ m) (hmk : m < k)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (he : k + c = 2*m + 2) :
    ∃ (ρ : Equiv.Perm (Fin k)) (n : Fin k → ℤ),
      (∑ i, n i) = -(m : ℤ) ∧ (∀ i, |n i + before m i| ≤ 2) ∧
      (∑ i, row m (n i) i (ρ i)) = benchmark k m c := by
  obtain ⟨ρ, hρ⟩ := rotate hmk
  let n := fun i => ticket m c i - high m i + high m (ρ i)
  have hn : ∑ i, n i = -(m : ℤ) := by
    have fit : m+c+1 ≤ k := by omega
    simp only [n, ticket, sum_add_distrib, sum_sub_distrib, Equiv.sum_comp ρ (high m),
      sum_before fit, sum_before (show c+1 ≤ k by omega)]
    omega
  refine ⟨ρ, n, hn, ?_, ?_⟩
  · intro i
    have h (a : ℕ) (j : Fin k) : 0 ≤ before a j ∧ before a j ≤ 1 := by
      unfold before
      split <;> omega
    have ht : -1 ≤ ticket m c i ∧ ticket m c i ≤ 0 := by
      unfold ticket before
      split_ifs <;> omega
    rw [abs_le]
    unfold n high
    have h₁ := h (m+1) i
    have h₂ := h (m+1) (ρ i)
    have h₃ := h m i
    omega
  · rw [← sum_minorant hm hmk hc hc' he (Equiv.refl (Fin k)) ρ n hn]
    apply sum_congr rfl
    intro i _
    have ht : turn m (n i) i (ρ i) = ticket m c i := by
      unfold turn n
      ring
    rw [row_split he, minorant, Equiv.refl_apply, ht, rotation_fits hk hm hc hc' he i _ (hρ i)]

theorem scale_rank {m : ℕ} (hm : m < k) (hupper : k ≤ 2*m+1) (i : Fin k) :
    2 * (k : ℝ) * rank (m+1) i = (W m i : ℝ) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < 2 * (k : ℝ) := by positivity
  have div (a : ℝ) : 2 * (k : ℝ) * (a / k) = 2 * a := by
    rw [mul_assoc, mul_div_cancel₀ _ kp.ne']
  unfold rank deficit W before
  rw [mul_max_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne', mul_sub, div]
  have ml : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
  have il : (i.val : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (show i.val ≤ 2*m+1 by omega)
  have ip : 0 ≤ (i.val : ℝ) := by positivity
  by_cases h : i.val ≤ m
  · rw [if_pos (show i.val < m+1 by omega), if_pos h]
    push_cast
    exact max_eq_left (by linarith)
  · rw [if_neg (show ¬i.val < m+1 by omega), if_neg h]
    push_cast
    rw [max_eq_right (by linarith)]
    ring

/-- The profile example uses D = v_m/2, c = 1, d = s = 1/2. -/
def exampleCost (m : ℕ) (π ρ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ) : ℝ :=
  price (fun i => (1/2) * deficit m i) (rank (m+1)) (rank (m+1)) 1 (1/2) (1/2) π ρ ξ u

theorem scale_example {m : ℕ} (hm : m < k) (hupper : k ≤ 2*m+1)
    (π ρ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ) :
    2 * (k : ℝ) * exampleCost m π ρ ξ u =
      ((∑ i, row m (u i - ξ i - before m i) (π i) (ρ i) : ℤ) : ℝ) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold exampleCost price
  rw [mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 * (k : ℝ)),
      row, Int.cast_max, mul_add, one_mul, scale_rank hm hupper, scale_rank hm hupper]
  unfold deficit
  push_cast
  have div : (k : ℝ) * ((m : ℝ) / k) = m := mul_div_cancel₀ _ kp.ne'
  congr 1
  linarith only [div]

/-- Extra cost in units 1/(2k). For odd k this rounds the lower bound
in the manuscript up to the next integer in these units. -/
def extra (k : ℕ) : ℤ :=
  if k % 2 = 0 then (k : ℤ) - 6 else ((k/2 : ℕ) : ℤ) - 1

def threshold (k : ℕ) : ℝ := (3/2) * (((k*k/4 : ℕ) : ℝ) / k)

theorem benchmark_formula {m c : ℕ} (hm : m = k/2) (he : k + c = 2*m + 2) :
    benchmark k m c = 3 * ((k*k/4 : ℕ) : ℤ) + extra k := by
  unfold extra benchmark
  split_ifs with parity
  · have hc : c = 2 := by omega
    have hk : k = 2*m := by omega
    have quot : k*k/4 = m*m := by
      rw [hk]
      ring_nf
      omega
    rw [quot, hk, hc]
    push_cast
    ring
  · have hc : c = 1 := by omega
    have hk : k = 2*m+1 := by omega
    have quot : k*k/4 = m*(m+1) := by
      rw [hk]
      ring_nf
      omega
    rw [quot, ← hm, hk, hc]
    push_cast
    ring

theorem scale_benchmark {m c : ℕ} (hk : 0 < k) (hm : m = k/2)
    (he : k + c = 2*m + 2) :
    2 * (k : ℝ) * (threshold k + (extra k : ℝ)/(2*k)) = (benchmark k m c : ℝ) := by
  rw [benchmark_formula hm he, mul_add, mul_div_cancel₀ _ (by positivity)]
  unfold threshold
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have h : (k : ℝ) * (((k*k/4 : ℕ) : ℝ) / k) = ((k*k/4 : ℕ) : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [h]

/-- Exact minimum over independent permutations and *all* zero-sum
integer changes. The minimum is attained with no first-end changes and
at most two copies moved at the second end in each slot. -/
theorem exact_minimum (hk : 5 ≤ k) :
    (∀ (π ρ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ),
      (∑ i, ξ i) = 0 → (∑ i, u i) = 0 →
      threshold k + (extra k : ℝ)/(2*k) ≤ exampleCost (k/2) π ρ ξ u) ∧
    (∃ (ρ : Equiv.Perm (Fin k)) (u : Fin k → ℤ),
      (∑ i, u i) = 0 ∧ (∀ i, |u i| ≤ 2) ∧
      exampleCost (k/2) (Equiv.refl _) ρ (fun _ => 0) u =
        threshold k + (extra k : ℝ)/(2*k)) := by
  let m := k/2
  let c := 2*m+2-k
  have hm : 2 ≤ m := by omega
  have hmk : m < k := by omega
  have hupper : k ≤ 2*m+1 := by omega
  have hc : 1 ≤ c := by omega
  have hc' : c ≤ 2 := by omega
  have he : k + c = 2*m+2 := by omega
  have hk' : 0 < k := by omega
  have kp : 0 < 2 * (k : ℝ) := by positivity
  have hb := scale_benchmark hk' (show m = k/2 by rfl) he
  constructor
  · intro π ρ ξ u hx hu
    have hn : ∑ i, (u i - ξ i - before m i) = -(m : ℤ) := by
      rw [sum_sub_distrib, sum_sub_distrib, hx, hu, sum_before hmk.le]
      ring
    apply (mul_le_mul_left kp).mp
    rw [hb, scale_example hmk hupper]
    exact_mod_cast lower hm hmk hc hc' he π ρ _ hn
  · obtain ⟨ρ, n, hn, hsmall, hv⟩ := attain hk hm hmk hc hc' he
    refine ⟨ρ, fun i => n i + before m i, ?_, hsmall, ?_⟩
    · rw [sum_add_distrib, hn, sum_before hmk.le, neg_add_cancel]
    apply mul_left_cancel₀ kp.ne'
    rw [scale_example hmk hupper, hb]
    simp only [sub_zero, add_sub_cancel_right, Equiv.refl_apply, hv]

/-- The input meets the centered and range hypotheses, and its cost
strictly exceeds 3h/2 when k=5 or k≥7, even with unbounded transfers. -/
theorem obstruction (hk : k = 5 ∨ 7 ≤ k) :
    (∑ i : Fin k, (1/2 : ℝ) * deficit (k/2) i) = 0 ∧
    (∀ i j : Fin k, (1/2 : ℝ) * deficit (k/2) i - (1/2) * deficit (k/2) j ≤ 1/2) ∧
    ∀ (π ρ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ),
      (∑ i, ξ i) = 0 → (∑ i, u i) = 0 →
      threshold k < exampleCost (k/2) π ρ ξ u := by
  have kp : 0 < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_sum, deficit_sum kp (by omega), mul_zero]
  · intro i j
    linarith only [deficit_range (k/2) i j]
  · intro π ρ ξ u hx hu
    have h : 0 < extra k := by
      unfold extra
      split_ifs <;> omega
    have hr : 0 < (extra k : ℝ) := by exact_mod_cast h
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity : 0 < (extra k : ℝ)/(2*k)))
      ((exact_minimum (show 5 ≤ k by omega)).1 π ρ ξ u hx hu)

end Obstruction


/-! ## The exact common-order rank charge -/

namespace Gamma

/-- Integer rank charge in units of 1/(2k). -/
def stair (a i : ℕ) : ℤ :=
  if i < a then (i : ℤ) else max (i : ℤ) (2*(a : ℤ))

/-- The endpoint with residue a wins over the baseline i exactly
from i=a up to the smaller of the next residue and 2a. -/
def bonus (a b i : ℕ) : ℤ :=
  if a ≤ i ∧ i < min b (2*a) then 2*(a : ℤ)-i else 0

theorem separate {a b i : ℕ} (hab : a ≤ b) (hi : i < k) :
    max (stair a i) (stair b i) = (i : ℤ) + bonus a b i + bonus b k i := by
  unfold stair bonus
  split_ifs <;> omega

theorem twice_range (q : ℤ) (n : ℕ) :
    2 * (∑ i ∈ range n, (q - (i : ℤ))) = (n : ℤ) * (2*q-n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem twice_prefix {n : ℕ} (hn : n ≤ k) (q : ℤ) :
    2 * (∑ i : Fin k, if i.val < n then q - (i.val : ℤ) else 0) =
      (n : ℤ) * (2*q-n+1) := by
  have hf : ((range k).filter fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then q - (i : ℤ) else 0) k,
      ← sum_filter, hf, twice_range]

theorem twice_index (k : ℕ) : 2 * (∑ i : Fin k, (i.val : ℤ)) = (k : ℤ)*(k-1) := by
  have h := twice_prefix (le_refl k) 0
  simp only [if_pos (Fin.isLt _), zero_sub, sum_neg_distrib] at h
  linarith only [h]

def width (a b : ℕ) : ℕ := min a (b-a)

theorem twice_bonus {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    2*(∑ i : Fin k, bonus a b i.val) =
      (width a b : ℤ) * (2*(a : ℤ)-width a b+1) := by
  have cutoff : min b (2*a) = a + width a b := by unfold width; omega
  have eq (i : Fin k) : bonus a b i.val =
      (if i.val < min b (2*a) then 2*(a : ℤ)-i.val else 0) -
      (if i.val < a then 2*(a : ℤ)-i.val else 0) := by
    unfold bonus
    split_ifs <;> omega
  simp only [eq, sum_sub_distrib]
  rw [mul_sub, twice_prefix (show min b (2*a) ≤ k by omega), twice_prefix (hab.trans hb),
    cutoff]
  push_cast
  ring

/-- The finite sum is a quadratic in the two endpoint interval lengths. -/
theorem twice_pair {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    2 * (∑ i : Fin k, max (stair a i.val) (stair b i.val)) =
      (k : ℤ)*(k-1) + (width a b : ℤ)*(2*(a : ℤ)-width a b+1) +
        (width b k : ℤ)*(2*(b : ℤ)-width b k+1) := by
  simp only [fun i : Fin k => separate hab i.isLt, sum_add_distrib]
  rw [mul_add, mul_add, twice_index, twice_bonus hab hb, twice_bonus hb le_rfl]

theorem pair_bound {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    4 * (∑ i : Fin k, max (stair a i.val) (stair b i.val)) ≤
      3*(k : ℤ)^2 - k := by
  let t : ℤ := width a b
  let u : ℤ := width b k
  have h1 : (a : ℤ)+t ≤ b := by unfold t width; omega
  have h2 : (b : ℤ)+u ≤ k := by unfold u width; omega
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hsq := sq_nonneg (4*(t+u) - (2*(k : ℤ)+1))
  have hdiff := sq_nonneg (t-u)
  have eq := twice_pair hab hb
  have h : 16*(∑ i : Fin k, max (stair a i.val) (stair b i.val)) ≤
      4*(3*(k : ℤ)^2-k) + 1 := by
    change 2 * _ = (k : ℤ)*(k-1)+t*(2*(a : ℤ)-t+1)+u*(2*(b : ℤ)-u+1) at eq
    linarith only [eq, hsq, hdiff, mul_le_mul_of_nonneg_right h1 ht,
      mul_le_mul_of_nonneg_right h2 ht, mul_le_mul_of_nonneg_right h2 hu]
  omega


/-- Exact numerator of the common-order bound. -/
def cap (k : ℕ) : ℤ := (3*(k : ℤ)^2 - k)/4

theorem pair_cap (a b : Fin k) :
    (∑ i : Fin k, max (stair a.val i.val) (stair b.val i.val)) ≤ cap k := by
  have h : 4 * (∑ i : Fin k, max (stair a.val i.val) (stair b.val i.val)) ≤
      3*(k : ℤ)^2 - k := by
    rcases le_total a.val b.val with hab | hab
    · exact pair_bound hab b.isLt.le
    · simpa only [fun i : Fin k => max_comm (stair b.val i.val) (stair a.val i.val)] using
        pair_bound hab a.isLt.le
  unfold cap
  omega

/-- For k ≥ 3 two adjacent intervals of equal length attain the integer
cap. The choice below rounds k/4 to its nearest integer, ties upward. -/
theorem pair_attain (hk : 2 ≤ k) :
    ∃ a b : Fin k, a.val = k - 2*((k+2)/4) ∧ b.val = k - ((k+2)/4) ∧
      (∑ i : Fin k, max (stair a.val i.val) (stair b.val i.val)) = cap k := by
  by_cases h : k = 2
  · subst k
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, ?_⟩
    have h := twice_pair (by decide : 0 ≤ 1) (by decide : 1 ≤ 2)
    change 2 * _ = 4 at h
    change (∑ i : Fin 2, max (stair 0 i.val) (stair 1 i.val)) = 2
    omega
  let m := (k+2)/4
  have hm : 1 ≤ m := by omega
  have h3 : 3*m ≤ k := by omega
  let a : Fin k := ⟨k-2*m, by omega⟩
  let b : Fin k := ⟨k-m, by omega⟩
  refine ⟨a,b,rfl,rfl,?_⟩
  have ha : a.val = k-2*m := rfl
  have hb : b.val = k-m := rfl
  have hw₁ : width a.val b.val = m := by unfold width; omega
  have hw₂ : width b.val k = m := by unfold width; omega
  have hq := twice_pair (show a.val ≤ b.val by omega) b.isLt.le
  rw [hw₁, hw₂] at hq
  have ha' : (a.val : ℤ) = (k : ℤ) - 2*(m : ℤ) := by omega
  have hb' : (b.val : ℤ) = (k : ℤ) - m := by omega
  have sq : 3*(k : ℤ)^2 - k -
      4*(∑ i : Fin k, max (stair a.val i.val) (stair b.val i.val)) =
        ((k : ℤ)-4*m)*((k : ℤ)-4*m+1) := by
    rw [ha', hb'] at hq
    linarith only [hq]
  have rem : (k : ℤ)-4*m = -2 ∨ (k : ℤ)-4*m = -1 ∨
      (k : ℤ)-4*m = 0 ∨ (k : ℤ)-4*m = 1 := by omega
  unfold cap
  rcases rem with h | h | h | h <;> rw [h] at sq <;> omega

theorem cap_le (hk : 2 ≤ k) : cap k ≤ 3 * ((k*k/4 : ℕ) : ℤ) := by
  by_cases h : k = 2
  · subst k; decide
  have hq : k*k ≤ 4*(k*k/4)+1 := by
    have hp : ∃ m : ℕ, k = 2*m ∨ k = 2*m+1 :=
      ⟨k/2, by omega⟩
    rcases hp with ⟨m, h | h⟩ <;> rw [h] <;> ring_nf <;> omega
  unfold cap
  rw [show (k : ℤ)^2 = ((k*k : ℕ) : ℤ) by rw [Nat.cast_mul, sq]]
  omega

/-- The exact discrete sparse exponent in the common rank order. -/
def gamma (k : ℕ) : ℝ := (cap k : ℝ) / (2*k)

theorem gamma_le (hk : 2 ≤ k) : gamma k ≤ Obstruction.threshold k := by
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : (cap k : ℝ) ≤ ((3 * ((k*k/4 : ℕ) : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr (cap_le hk)
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
  rw [gamma, div_le_iff₀ (by positivity), Obstruction.threshold]
  have ht : (k : ℝ) * (((k*k/4 : ℕ) : ℝ) / k) = ((k*k/4 : ℕ) : ℝ) :=
    mul_div_cancel₀ _ kp.ne'
  linarith only [h, ht]

theorem scaled_pure (a i : Fin k) :
    2*(k : ℝ) * rank a.val i = (stair a.val i.val : ℝ) := by
  have kp : (0:ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
  have hp : 0 < 2 * (k : ℝ) := by positivity
  have ht : 2*(k : ℝ) * ((a.val : ℝ)/k) = 2*(a.val : ℝ) := by
    rw [mul_assoc, mul_div_cancel₀ _ kp.ne']
  unfold rank deficit before stair
  rw [mul_max_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne', mul_sub, ht]
  split_ifs
  · push_cast
    have ha : (a.val : ℝ) ≤ k := by exact_mod_cast a.isLt.le
    exact max_eq_left (by linarith only [ha, Nat.cast_nonneg (α := ℝ) i.val])
  · push_cast
    simp

theorem scaled_pair (a b : Fin k) :
    2*(k : ℝ) * (∑ i : Fin k, max (rank a.val i) (rank b.val i)) =
      ((∑ i : Fin k, max (stair a.val i.val) (stair b.val i.val) : ℤ) : ℝ) := by
  rw [mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*(k : ℝ)), scaled_pure a,
    scaled_pure b, Int.cast_max]

theorem pure_bound (a b : Fin k) :
    (∑ i : Fin k, max (rank a.val i) (rank b.val i)) ≤ gamma k := by
  have kp : 0 < k := lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  rw [gamma, le_div_iff₀ (by positivity), mul_comm, scaled_pair]
  exact Int.cast_le.mpr (pair_cap a b)

theorem sharp (hk : 2 ≤ k) :
    ∃ a b : Fin k, a.val = k - 2*((k+2)/4) ∧ b.val = k - ((k+2)/4) ∧
      (∑ i : Fin k, max (rank a.val i) (rank b.val i)) = gamma k := by
  obtain ⟨a,b,ha,hb,h⟩ := pair_attain hk
  have kp : 0 < k := by omega
  refine ⟨a,b,ha,hb,?_⟩
  rw [gamma, eq_div_iff (by positivity), mul_comm, scaled_pair, h]

/-- The integer quotient is also the two equal bonus intervals formula.
The remainder of 3k²-k upon division by four is 0 or 2. -/
theorem cap_formula (k : ℕ) :
    let u : ℤ := ((k+2)/4 : ℕ)
    2*cap k = (k : ℤ)*(k-1) + 2*u*(2*k+1-4*u) := by
  let u : ℤ := ((k+2)/4 : ℕ)
  change 2*cap k = (k : ℤ)*(k-1) + 2*u*(2*k+1-4*u)
  let w := (k : ℤ) - 4*u
  have he : 3*(k : ℤ)^2-k =
      2*((k : ℤ)*(k-1) + 2*u*(2*k+1-4*u)) + w*(w+1) := by
    unfold w
    ring
  have rem : w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 := by unfold w u; omega
  have parity : (k : ℤ)*(k-1) = 2*((k : ℤ)*(k-1)/2) := by
    have hp : ∃ m : ℤ, (k : ℤ) = 2*m ∨ (k : ℤ) = 2*m+1 :=
      ⟨(k : ℤ)/2, by omega⟩
    rcases hp with ⟨m, h | h⟩ <;> rw [h] <;> ring_nf <;> omega
  have even : 2*u*(2*k+1-4*u) = 2*(u*(2*k+1-4*u)) := by ring
  rw [even] at he ⊢
  unfold cap
  rcases rem with h | h | h | h <;> rw [h] at he <;> omega

/-- The exact formula in the units of the paper. -/
theorem gamma_formula (k : ℕ) :
    let u : ℝ := ((k+2)/4 : ℕ)
    gamma k = ((k : ℝ)*(k-1) + 2*u*(2*k+1-4*u))/(4*k) := by
  let u : ℝ := ((k+2)/4 : ℕ)
  have h := congrArg (fun z : ℤ => (z : ℝ)) (cap_formula k)
  dsimp only at h
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one] at h
  change (cap k : ℝ) / (2*k) = ((k : ℝ)*(k-1) + 2*u*(2*k+1-4*u))/(4*k)
  unfold u
  rw [← h, show 4*(k:ℝ) = 2*(2*k) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem gamma_two : gamma 2 = 1/2 := by
  rw [gamma, show cap 2 = 2 by decide]
  norm_num


/-! ### Passing from residues to the profiles used at the two ends -/

/-- A profile is a convex mixture of pure rank charges. -/
def Profile (U : Fin k → ℝ) : Prop :=
  ∃ μ : Fin k → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a) = 1 ∧
    ∀ i, U i = ∑ a, μ a * rank a.val i

theorem pure_profile (a : Fin k) : Profile (fun i : Fin k => rank a.val i) := by
  refine ⟨fun b => if b = a then 1 else 0, ?_, ?_, ?_⟩
  · intro b
    by_cases h : b = a <;> simp [h]
  · simp
  · intro i
    simp

/-- With one side fixed, averaging pure profiles cannot increase the bound. -/
theorem mixture_left {U V : Fin k → ℝ} (hu : Profile U)
    (hb : ∀ a : Fin k, (∑ i, max (rank a.val i) (V i)) ≤ gamma k) :
    (∑ i, max (U i) (V i)) ≤ gamma k := by
  obtain ⟨μ, hn, hs, hU⟩ := hu
  calc
    _ ≤ ∑ i, ∑ a, μ a * max (rank a.val i) (V i) := by
      apply sum_le_sum
      intro i _
      apply max_le
      · rw [hU]
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hn a)
      · calc
          V i = ∑ a, μ a * V i := by rw [← sum_mul, hs, one_mul]
          _ ≤ _ := sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (le_max_right _ _) (hn a)
    _ ≤ gamma k := by
      rw [sum_comm]
      calc
        _ ≤ ∑ a, μ a * gamma k := by
          apply sum_le_sum
          intro a _
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hb a) (hn a)
        _ = _ := by rw [← sum_mul, hs, one_mul]

theorem profile_bound {U V : Fin k → ℝ} (hu : Profile U) (hv : Profile V) :
    (∑ i, max (U i) (V i)) ≤ gamma k := by
  apply mixture_left hu
  intro a
  calc
    _ = ∑ i, max (V i) (rank a.val i) := sum_congr rfl fun _ _ => max_comm _ _
    _ ≤ _ := mixture_left (V := fun i => rank a.val i) hv fun b => pure_bound b a

/-- The upper bound and a witness for the maximum over all profiles,
in the same rank order at the two ends. -/
theorem exact_maximum (hk : 2 ≤ k) :
    (∀ U V : Fin k → ℝ, Profile U → Profile V → (∑ i, max (U i) (V i)) ≤ gamma k) ∧
    (∃ U V : Fin k → ℝ, Profile U ∧ Profile V ∧ (∑ i, max (U i) (V i)) = gamma k) ∧
    gamma k ≤ (3/2) * (((k*k/4 : ℕ) : ℝ) / k) := by
  obtain ⟨a,b,_,_,h⟩ := sharp hk
  exact ⟨fun _ _ => profile_bound, ⟨_, _, pure_profile a, pure_profile b, h⟩, gamma_le hk⟩

#print axioms sum_before
#print axioms deficit_sum
#print axioms deficit_range
#print axioms Obstruction.split_rank
#print axioms Obstruction.sum_high
#print axioms Obstruction.sum_negative
#print axioms Obstruction.charge
#print axioms Obstruction.charge_eq
#print axioms Obstruction.row_split
#print axioms Obstruction.row_bound
#print axioms Obstruction.sum_minorant
#print axioms Obstruction.lower
#print axioms Obstruction.rotate
#print axioms Obstruction.rotation_fits
#print axioms Obstruction.attain
#print axioms Obstruction.scale_rank
#print axioms Obstruction.scale_example
#print axioms Obstruction.benchmark_formula
#print axioms Obstruction.scale_benchmark
#print axioms Obstruction.exact_minimum
#print axioms Obstruction.obstruction
#print axioms separate
#print axioms twice_range
#print axioms twice_prefix
#print axioms twice_index
#print axioms twice_bonus
#print axioms twice_pair
#print axioms pair_bound

#print axioms pair_cap
#print axioms pair_attain
#print axioms cap_le
#print axioms gamma_le
#print axioms scaled_pure
#print axioms scaled_pair
#print axioms pure_bound
#print axioms sharp
#print axioms cap_formula
#print axioms gamma_formula
#print axioms gamma_two
#print axioms pure_profile
#print axioms mixture_left
#print axioms profile_bound
#print axioms exact_maximum

end Gamma

end RankProfile
