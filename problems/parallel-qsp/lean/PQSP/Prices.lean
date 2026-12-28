import PQSP.Powers

/-! Arithmetic in the same-cap comparison. Fourier probability estimates
and positive decompositions enter as explicit hypotheses. -/

noncomputable section
namespace PQSP.Prices
open Finset

/-- If Z lies in the unit interval on every word, 2Z-1 prices a signed
sum from below. The normalization is evaluated at the common point one. -/
theorem dual {ι : Type*} (s : Finset ι) (c z : ι → ℝ)
    (total : (∑ i ∈ s, c i) = 1)
    (h : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    2 * (∑ i ∈ s, c i * z i) - 1 ≤ ∑ i ∈ s, |c i| := by
  calc
    _ = ∑ i ∈ s, c i * (2 * z i - 1) := by
      simp_rw [mul_sub, mul_one, show ∀ i, c i * (2*z i) = 2 * (c i * z i) by
        intro i; ring]
      rw [sum_sub_distrib, ← mul_sum, total]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have m : |2*z i - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(h i hi).1, (h i hi).2]
      exact mul_le_of_le_one_right (abs_nonneg _) m

/-- For t letters, n=2^t. The mass at zero pays for a weight of eight
on the top frequency instead of two. -/
theorem top (n z r mid last : ℝ)
    (hn : 8 ≤ n) (hr : r ≤ 1/2) (hm : 1/n ≤ mid)
    (hl : last ≤ 2/n^2) (h : z ≤ 2*(r-mid)+6*last) :
    z ≤ 1 := by
  have pos : 0 < n := by linarith
  have h' : 6 * (2 / n^2) ≤ 2 * (1/n) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity : 0 < n^2) pos).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ n-8) pos.le]
  linarith

/-- The reduction after truncating the new cumulative coefficients. -/
theorem reduce (y : ℝ) (n : ℕ) :
    (1+y)^(n+1) = (1+y)^n + y +
      y^2 * (∑ a ∈ range n, (1+y)^a) := by
  have dif : y * (∑ a ∈ range n, (1+y)^a) = (1+y)^n - 1 := by
    rw [mul_sum]
    calc
      _ = ∑ a ∈ range n, ((1+y)^(a+1) - (1+y)^a) := by
        refine sum_congr rfl fun a _ => ?_
        rw [pow_succ]; ring
      _ = _ := by rw [sum_range_sub (fun a => (1+y)^a), pow_zero]
  rw [pow_succ]
  linear_combination -y * dif

/-- Restoring the leading term leaves just the two negative masses
D-e and 8e before normalization. -/
theorem formula (p t s : ℝ) (hp : 1 < p) (ht : 0 < t) :
    let e := 2/t
    let D := p*(1-s*e)/(p-1)-1
    1 + 2 * ((D-e)+8*e)/t =
      1 + 2/((p-1)*t) + 4/t^2*(7-s*p/(p-1)) := by
  dsimp only
  have h : 0 < p-1 := by linarith
  field_simp
  ring

/-- A strict increase over the relaxed-cap budget need not add more
than one trial. Here the upper endpoint is the power-fifteen price. -/
theorem fifteen (A : ℝ) (hl : 1 < A)
    (hu : A ≤ 3758112881/3758096384) :
    ⌈73780 * A^2⌉₊ = 73781 :=
  PQSP.Powers.trials 23 A (le_refl _) hl (hu.trans (by norm_num))

/-- Below the crossover, retaining only the first correction already
excludes 73781. -/
theorem thirteen (A : ℝ) (h : 1 + 2/(12*2^13) ≤ A) :
    73781 < ⌈73780 * A^2⌉₊ := by
  rw [Nat.lt_ceil]
  calc
    _ < 73780 * (1 + 2/((12:ℝ)*2^13))^2 := by norm_num
    _ ≤ _ := by gcongr

/-- Bound for the exceptional power from the probability of an index
in the lattice, its zero atom and its two highest frequencies. -/
theorem five (Z r p0 p6 p8 p10 : ℝ) (pr : r ≤ 3/8)
    (small : 2*p6 ≤ r) (a : p8 ≤ p0) (b : 2*p8 ≤ r) (c : p10 ≤ 2/4^4)
    (lo : (1-r)/8 - p6/4 ≤ Z)
    (hi : Z ≤ (1-r)/8 + 7*r/4 - 7*p0/4 + 9*p8/4 + 25*p10/4) :
    0 ≤ Z ∧ Z ≤ 1 := by
  constructor <;> linarith

end PQSP.Prices
