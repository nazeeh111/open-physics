import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite estimates in the three-slab criterion.

These lemmas cover scalar inequalities on a conditional pair,
propagation and its iteration, weighted spectral tests, the time
filter and transfer to positive energy. The Wilson estimates,
analytic interpolation, conditional expectations and comparison with
the physical field space are treated in the paper.
-/
namespace RotatingBridges
open Finset

section Pair

variable {a b c d M x y z q r e : ℝ}

/-- The covariance defect uses uncentered tests bounded by M. -/
theorem clipped_projection (h : b^2 ≤ c*a*b + M^2*d) :
    b^2 ≤ c^2*a^2 + 2*M^2*d := by
  nlinarith only [h, sq_nonneg (c*a-b)]

/-- The loss after subtracting the projection onto one coordinate. -/
theorem fiber_retention (hpos : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ a)
    (hd : 0 ≤ d) (h : b^2 ≤ c*a*b + M^2*d)
    (hres : r^2 ≤ b^2 - b^4/a^2) :
    r^2 ≤ c^2*(a^2-b^2) + 2*M^2*d := by
  rcases hpos.eq_or_lt with he | ha
  · have hz : b = 0 := by linarith
    rw [hz] at hres
    rw [hz, ← he]
    have hz' : r^2 ≤ 0 := by simpa using hres
    have hf : r = 0 := by nlinarith only [hz']
    rw [hf]
    nlinarith only [mul_nonneg (sq_nonneg M) hd]
  have hratio := clipped_projection h
  have hdel : 0 ≤ a^2-b^2 := sub_nonneg.mpr (pow_le_pow_left₀ hb hle 2)
  have hprod := mul_le_mul_of_nonneg_right hratio hdel
  have hext : 0 ≤ 2*M^2*d*b^2 := by positivity
  apply hres.trans
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [mul_sub, mul_div_cancel₀ _ (pow_pos ha 2).ne']
  linarith only [hprod, hext]

theorem fiber_to_norm (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : r^2 ≤ x^2+e^2) : r ≤ x+e := by
  apply le_of_sq_le_sq _ (add_nonneg hx he)
  nlinarith only [h, mul_nonneg hx he]

/-- The neighbor recurrence, including small gradients. -/
theorem recurrence (hc : 0 < c) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^2 ≤ x*y+(c*x+e)*z) :
    x ≤ y+c*z+e/c := by
  by_cases ht : x ≤ c*z
  · exact ht.trans (by linarith only [hy, div_nonneg he hc.le])
  have hp : 0 < x := lt_of_le_of_lt (mul_nonneg hc.le hz) (lt_of_not_ge ht)
  have ha := mul_le_mul_of_nonneg_left (le_of_not_ge ht) he
  apply le_of_mul_le_mul_left _ hp
  apply le_of_mul_le_mul_left _ hc
  have hh := mul_le_mul_of_nonneg_left h hc.le
  rw [show c * (x*(y+c*z+e/c)) = c*x*(y+c*z)+e*x by field_simp; ring]
  linarith only [ha, hh]

theorem update_twice (hc : 0 ≤ c) (hx : x ≤ 2*c*y+e)
    (hy : y ≤ 2*c*z+e) : x ≤ (2*c)^2*z+(1+2*c)*e := by
  linarith only [hx, mul_le_mul_of_nonneg_left hy hc]

theorem propagate (r d u : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hd : 0 ≤ d) (f : ℕ → ℝ) (h0 : f 0 ≤ u)
    (hs : ∀ n, f (n+1) ≤ r*f n+d) (n : ℕ) :
    f n ≤ r^n*u + d/(1-r) := by
  have hp : 0 < 1-r := sub_pos.mpr hr'
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact h0.trans (le_add_of_nonneg_right (div_nonneg hd hp.le))
  | succ n ih =>
    apply (hs n).trans
    have hmul := mul_le_mul_of_nonneg_left ih hr
    have hd0 : r*(d/(1-r))+d = d/(1-r) := by field_simp; ring
    rw [pow_succ]
    linarith only [hmul, hd0]

theorem weighted_power (w c : ℝ) (j : ℕ)
    (h : w ≤ ((2*c)^(2*j))^2) :
    w ≤ (4*c^2)^(2*j) := by
  rw [show 4*c^2 = (2*c)^2 by ring, ← pow_mul, mul_comm (2:ℕ) (2*j)]
  rw [← pow_mul] at h
  exact h
end Pair

section Spectral

/-- A positive lower bound for a high spectral window cannot
persist if all even moments contract at a smaller base. -/
theorem high_window_empty (w C a b : ℝ)
    (hw : 0 ≤ w) (hC : 0 ≤ C) (ha : 0 ≤ a) (hlt : a < b)
    (hm : ∀ j : ℕ, w * b^(2*j) ≤ C * a^(2*j)) : w = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hw (Ne.symm h)
  have hb := ha.trans_lt hlt
  have hq : 0 ≤ a/b := div_nonneg ha hb.le
  have hq1 : a/b < 1 := (div_lt_one hb).mpr hlt
  have hq2 : (a/b)^2 < 1 := by
    have hh := mul_pos (sub_pos.mpr hq1) (show 0 < 1+a/b by positivity)
    nlinarith only [hh]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (div_pos hp (show 0 < C+1 by positivity)) hq2
  have hz := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hj
  rw [← pow_mul, div_pow, div_mul_eq_mul_div₀] at hz
  have hsmall := (div_lt_iff₀ (pow_pos hb (2*j))).mp hz
  have hpos := pow_nonneg ha (2*j)
  linarith only [hsmall, hpos, hm j]

/-- The Chebyshev denominator has the argument cosh(2 alpha). -/
theorem chebyshev_argument {c : ℝ} (hc : 0 < c) :
    2/(4*c^2)-1 = 2*(1/(2*c))^2-1 := by
  field_simp
  ring

theorem chebyshev_window {c x : ℝ} (hc : 0 < c)
    (hx : 0 ≤ x) (h : x ≤ 4*c^2) :
    -1 ≤ 2*x/(4*c^2)-1 ∧ 2*x/(4*c^2)-1 ≤ 1 := by
  constructor
  · linarith only [show 0 ≤ 2*x/(4*c^2) by positivity]
  · suffices h' : 2*x/(4*c^2) ≤ 2 by linarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem threshold_parameter {c q : ℝ} (hp : 0 < q) (hl : q < 1)
    (hc : c = q/(1+q^2)) :
    0 < c ∧ c < 1/2 ∧ (q+1/q)/2 = 1/(2*c) := by
  rw [hc]
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos (show 0 < 1-q by linarith)]
  · field_simp
    ring

theorem gram_weight {ι : Type} [Fintype ι] (w x : ι → ℝ)
    (k : ℕ) :
    (∑ i, w i * x i ^ k) - (∑ i, w i * x i ^ (k+1))
      = ∑ i, w i * (1-x i) * x i ^ k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem weighted_polynomial {ι : Type} [Fintype ι] (w x p : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ≤ 1)
    {b : ℝ} (hp : ∀ i, x i < 1 → (p i)^2 ≤ b^2) :
    (∑ i, w i * (1-x i) * (p i)^2) ≤ (∑ i, w i * (1-x i)) * b^2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (hx i).eq_or_lt with he | hlt
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (hp i hlt)
      (mul_nonneg (hw i) (sub_nonneg.mpr (hx i)))

theorem frozen_mass (c : ℝ) (k : ℕ) : c * (1-(1:ℝ)) * 1^k = 0 := by simp

theorem shift_difference (q z : ℝ) (k : ℕ) :
    q*(z^k-z^(k+1))-(z^(k+1)-z^(k+2)) = (q-z)*(1-z)*z^k := by
  rw [pow_succ z (k+1), pow_succ z k]
  ring

theorem forbidden_sign {q z : ℝ} (h : q < z) (h' : z < 1) :
    (q-z)*(1-z) < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr h')

theorem band_margin {m P p E d : ℝ}
    (hp : p ≤ P) (he : 0 ≤ E) (hd : 0 < d)
    (hs : m^2+p^2 ≤ E^2) (hb : (P+d)^2 = P^2+m^2) :
    d ≤ E-p := by
  by_contra! h
  have h1 : E^2 < (p+d)^2 := by
    nlinarith only [mul_pos (show 0 < p+d-E by linarith) (show 0 < p+d+E by linarith)]
  linarith only [h1, hs, hb, mul_le_mul_of_nonneg_right hp hd.le]

end Spectral

section Frozen

/-- Subtracting frozen data does not change the measured weighted
Gram entries, even if the three raw norms separately diverge. -/
theorem fixed_component_cancels (s : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (s n+a) - (s (n+1)+a) = s n - s (n+1) := by ring

theorem product_exception (p : ℝ) (n : ℕ) :
    1-(1-p)^(n+1) = (1-(1-p)^n)+p*(1-p)^n := by
  rw [pow_succ]
  ring

theorem event_excess (a b x c : ℝ) (hx : x ≤ a*b) (hb : a*b ≤ 1)
    (hc : c ≤ 1) : x - c*a*b ≤ 1-c := by
  linarith only [hx,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

theorem pair_average_deletion (M a x y : ℝ) (hM : 0 < M)
    (h : x = (M*a+M*(M-1)*y)/(M^2)) :
    x-y = (a-y)/M := by
  rw [h]
  field_simp
  ring

theorem fourth_difference (a b c d e : ℝ) :
    (a-2*b+c)-2*(b-2*c+d)+(c-2*d+e) =
      a-4*b+6*c-4*d+e := by ring

theorem lattice_shell (n : ℝ) :
    (2*n+1)^3-(2*n-1)^3 = 24*n^2+2 := by ring

end Frozen

#print axioms clipped_projection
#print axioms fiber_retention
#print axioms fiber_to_norm
#print axioms recurrence
#print axioms update_twice
#print axioms propagate
#print axioms weighted_power
#print axioms high_window_empty
#print axioms chebyshev_argument
#print axioms chebyshev_window
#print axioms threshold_parameter
#print axioms gram_weight
#print axioms weighted_polynomial
#print axioms frozen_mass
#print axioms shift_difference
#print axioms forbidden_sign
#print axioms band_margin
#print axioms fixed_component_cancels
#print axioms product_exception
#print axioms event_excess
#print axioms pair_average_deletion
#print axioms fourth_difference
#print axioms lattice_shell

end RotatingBridges
