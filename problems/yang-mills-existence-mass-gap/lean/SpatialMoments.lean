import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar estimates in Spatial moments of a Wilson momentum density.
The Wilson comparison, charge law and stress disintegration are
mathematical inputs only, outside the scope of this file.
-/
noncomputable section
namespace SpatialMoments
open Finset

/-- A shell of squared mass s. The maximizing radius is u and the
maximizing energy is z. Length units absorb d. -/
theorem radial_maximum {x u y z s : ℝ} (hu : 0 < u)
    (hy : 0 ≤ y) (hs : 0 ≤ s) (hyx : y^2 = x^2+s)
    (hzu : z^2 = u^2+s) (hcrit : u^2 = z) :
    x * Real.exp (1-y) ≤ u * Real.exp (1-z) := by
  have hz : 0 < z := hcrit ▸ pow_pos hu 2
  have hdiff : 0 ≤ (z*y)^2 - (u*x+s)^2 := by
    rw [mul_pow, hzu, hyx]
    nlinarith only [mul_nonneg hs (sq_nonneg (x-u))]
  have hdot : u*x+s ≤ z*y := by
    by_contra! h
    have hle := mul_nonneg hz.le hy
    nlinarith only [hdiff, h, hle]
  have hbound : x ≤ u * ((y-z)+1) := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [hdot, hzu, hcrit, congrArg (· * y) hcrit, congrArg (· * z) hcrit]
  have h := hbound.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-z)) hu.le)
  calc
    _ ≤ u * Real.exp (y-z) * Real.exp (1-y) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem radial_strict {z : ℝ} (hz : 1 < z) :
    z * Real.exp (2*(1-z)) < 1 := by
  rw [show 2*(1-z) = -(2*(z-1)) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (Real.exp_pos _)).mpr
  linarith only [hz, Real.add_one_le_exp (2*(z-1))]

theorem squares (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1)^2 =
      (n:ℝ) * ((n:ℝ)+1) * (2*(n:ℝ)+1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The logarithmic window appears with this exact change of weight. -/
theorem change_weight {K z : ℝ} (hK : 0 < K) (hz : 0 < z) :
    z^2 / K * (min K (1/z))^3 = min ((K*z)^2) (1/(K*z)) := by
  have hp : (min K (1/z))^3 = min (K^3) ((1/z)^3) := by
    rcases le_total K (1/z) with h|h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hK.le h 3)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (by positivity) h 3)]
  rw [hp, mul_min_of_nonneg _ _ (by positivity : 0 ≤ z^2 / K)]
  congr 1 <;> field_simp <;> ring

/-- A finite exponential sum majorizes the entire two-sided weight
required for the infrared rotation-charge estimate. -/
theorem scale_kernel {K : ℕ} (hK : 1 ≤ K) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    Real.exp (-1) / 24 * min (((K:ℝ)*z)^2) (1/((K:ℝ)*z)) ≤
      z^2 / (K:ℝ) * ∑ i ∈ range K, ((i:ℝ)+1)^2 * Real.exp (-((i:ℝ)+1)*z) := by
  have hKr : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := lt_of_lt_of_le zero_lt_one hKr
  let u := min (K:ℝ) (1/z)
  let m := ⌊u⌋₊
  have hu : 1 ≤ u := le_min hKr ((le_div_iff₀ hz).mpr (by simpa using hz'))
  have h0 : 0 ≤ u := zero_le_one.trans hu
  have hm : (m:ℝ) ≤ u := Nat.floor_le h0
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hu)
  have hm1r : 1 ≤ (m:ℝ) := by exact_mod_cast hm1
  have hmu : u ≤ 2*(m:ℝ) := by
    have hi : u < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hm1r,hi]
  have hmk : m ≤ K := by
    have hi : (m:ℝ) ≤ K := hm.trans (min_le_left _ _)
    exact_mod_cast hi
  have hmz : (m:ℝ)*z ≤ 1 := (le_div_iff₀ hz).mp (hm.trans (min_le_right _ _))
  have hsq : u^3/24 ≤ ∑ i ∈ range m, ((i:ℝ)+1)^2 := by
    rw [squares]
    nlinarith only [pow_le_pow_left₀ h0 hmu 3, sq_nonneg (m:ℝ), hm1r]
  rw [← change_weight hp hz, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = u^3/24 * Real.exp (-1) := by unfold u; ring
    _ ≤ (∑ i ∈ range m, ((i:ℝ)+1)^2) * Real.exp (-1) :=
      mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ ≤ ∑ i ∈ range m, ((i:ℝ)+1)^2 * Real.exp (-((i:ℝ)+1)*z) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have he : (i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith only [(mul_le_mul_of_nonneg_right he hz.le).trans hmz]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hmk)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

/-- The sequence v is indexed from zero and stands for k^(5/2) H_k
at k=i+1. This definition is W at order n+1. -/
def average (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (n+1), ((i:ℝ)+1)*v i) / ((n:ℝ)+1)

theorem average_step (v : ℕ → ℝ) (n : ℕ) :
    average v n + v (n+1) =
       average v (n+1) + average v n / ((n:ℝ)+2) := by
  unfold average
  rw [sum_range_succ _ (n+1), Nat.cast_succ,
    show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  field_simp
  ring

theorem abel (v : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), v i =
       average v n + ∑ j ∈ range n, average v j / ((j:ℝ)+2) := by
  induction n with
  | zero => simp [average]
  | succ n ih =>
    rw [sum_range_succ _ (n+1), ih, sum_range_succ]
    linarith only [average_step v n]

#print axioms radial_maximum
#print axioms radial_strict
#print axioms squares
#print axioms change_weight
#print axioms scale_kernel
#print axioms average_step
#print axioms abel
end SpatialMoments
