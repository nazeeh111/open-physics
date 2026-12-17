import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Card

/-! Finite inequalities for zero spatial momentum counts.
Analytic convergence, positivity of the transfer and the continuum phase
hypotheses are separate parts of the paper. -/

namespace CenterMomentum

/-- Bessel permits a total of K low invariant projections. -/
theorem exceptional_mass {I : Type*} (s : Finset I) (m : I → ℝ)
    (h : ∀ i ∈ s, m i ≤ 1) :
    (∑ i ∈ s, m i) ≤ (s.card : ℝ) := by
  simpa using Finset.sum_le_sum h

/-- From total squared mass k and exceptional mass B ≤ K. -/
theorem split_mass (x k B K : ℝ) (hx : x ≤ 1) (hB : B ≤ K) :
    B + x*(k-B) ≤ k*x+K*(1-x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hx)]

/-- Rank comparison after Cauchy in the nonnegative kernel. -/
theorem rank_transfer (k K x y : ℝ) (hk : 0 < k) (hxy : x < y^2)
    (hc : k^2*y^2 ≤ k*(k*x+K*(1-x))) :
    k ≤ (1-x)/(y^2-x)*K := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hxy)]
  apply le_of_mul_le_mul_left _ hk
  nlinarith

/-- The mesh coefficient stays bounded when x and y² approach one
with distinct positive limiting slopes. -/
theorem slope_bound (x y g d a : ℝ) (ha : 0 < a) (hg : 0 ≤ g) (hd : 0 < d)
    (hx : 1-x ≤ g*a) (hy : d*a ≤ y^2-x) :
    (1-x)/(y^2-x) ≤ g/d := by
  have hp := lt_of_lt_of_le (mul_pos hd ha) hy
  rw [div_le_div_iff₀ hp hd]
  nlinarith [mul_le_mul_of_nonneg_left hy hg, mul_le_mul_of_nonneg_right hx hd.le]

/-- A uniform bound for each specified order of a discrete derivative.
First handle order one by summing powers backwards. -/
theorem geometric_one (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    ((n:ℝ)+1)*(1-r)*r^n ≤ 1-r^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : r^(n+1) ≤ r^n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h0 n) h1
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hnn := mul_nonneg (show (0:ℝ) ≤ n+1 by linarith) (sub_nonneg.mpr h1)
    have hstep := mul_le_mul_of_nonneg_left hpow hnn
    rw [Nat.cast_succ, pow_succ r (n+1)]
    nlinarith

/-- The ratio estimate for shifted monomials, with l=s(n+1). -/
theorem geometric_power (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n s : ℕ) :
    ((n:ℝ)+1)^s * (1-r)^s * r^(n*s) ≤ 1 := by
  have h := geometric_one r h0 h1 n
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hnn := mul_nonneg (show (0:ℝ) ≤ n+1 by linarith) (sub_nonneg.mpr h1)
  have hle : ((n:ℝ)+1)*(1-r)*r^n ≤ 1 := by nlinarith [pow_nonneg h0 (n+1)]
  rw [pow_mul, ← mul_pow, ← mul_pow]
  exact pow_le_one₀ (mul_nonneg hnn (pow_nonneg h0 n)) hle

/-- Factoring a forward difference of a transfer monomial. -/
theorem difference_step (x y : ℝ) (h g : ℕ) :
    x^(h+1)*y^g - x^h*y^(g+1) = (x-y)*x^h*y^g := by
  rw [pow_succ, pow_succ]
  ring

/-- The fourth difference beats the three-dimensional shell volume. -/
theorem shell_scale (S a : ℝ) (hs : 0 < S) (ha : 0 < a) :
    S^3*(a/S)^4/a^4 = 1/S := by
  field_simp
  ring

/-- Simultaneous occupancy forbids any smaller rank cap. -/
theorem distinct_lines {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (h : Function.Injective f) :
    Fintype.card I ≤ Fintype.card J := Fintype.card_le_of_injective f h

/-- Exactly the strict separation needed in the contradiction. -/
theorem choose_window (g m : ℝ) (h : 4*m < g) :
    ∃ b : ℝ, 2*m < b ∧ 2*b < g := by
  exact ⟨m+g/4, by linarith, by linarith⟩

/-- The offsets in the second grid coordinate remain distinct. -/
theorem clone_offset (l z i j : ℝ) (hl : 0 < l) (h : i ≠ j) :
    (z+i)/l^2 ≠ (z+j)/l^2 := by
  intro heq
  have hz := (div_left_inj' (pow_pos hl 2).ne').mp heq
  exact h (add_left_cancel hz)

/-- An arbitrarily large count contradicts the limiting rank estimate
whenever twice the tested energy is less than the zero-sector threshold. -/
theorem window_contradiction (g b K D : ℝ) (hg : 2*b < g)
    (hsize : K * g / (g-2*b) < D)
    (hocc : D * (g-2*b) ≤ K*g) : False := by
  exact (not_lt.mpr hocc) ((div_lt_iff₀ (sub_pos.mpr hg)).mp hsize)

/-- When distinct invariant masses accumulate already at m, the
rank comparison has a test window whenever 2m < g. -/
theorem nonisolated_window (g m : ℝ) (h : 2*m < g) :
    ∃ b : ℝ, m < b ∧ 2*b < g := by
  exact ⟨m/2+g/4, by linarith, by linarith⟩

/-- Mixed trace and the Bessel bound control the rank also when auxiliary
symmetries need not preserve a single momentum. -/
theorem orbit_rank (k D K x y : ℝ) (hk : 0 < k) (hD : 0 < D)
    (hxy : x < y^2)
    (hc : (k*D)^2*y^2 ≤ (k*D)*(k*D*x+K*D^2*(1-x))) :
    k ≤ D*((1-x)/(y^2-x))*K := by
  have b := rank_transfer (k*D) (K*D^2) x y (mul_pos hk hD) hxy hc
  apply le_of_mul_le_mul_right _ hD
  calc
    k*D ≤ (1-x)/(y^2-x)*(K*D^2) := b
    _ = D*((1-x)/(y^2-x))*K * D := by ring

end CenterMomentum

#print axioms CenterMomentum.orbit_rank
#print axioms CenterMomentum.window_contradiction
#print axioms CenterMomentum.nonisolated_window
#print axioms CenterMomentum.exceptional_mass
#print axioms CenterMomentum.split_mass
#print axioms CenterMomentum.rank_transfer
#print axioms CenterMomentum.slope_bound
#print axioms CenterMomentum.geometric_one
#print axioms CenterMomentum.geometric_power
#print axioms CenterMomentum.difference_step
#print axioms CenterMomentum.shell_scale
#print axioms CenterMomentum.distinct_lines
#print axioms CenterMomentum.choose_window
#print axioms CenterMomentum.clone_offset
