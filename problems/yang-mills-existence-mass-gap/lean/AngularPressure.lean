import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic parts of the angular estimate for Wilson traces. The finite
subdivision of the specified polynomial is checked with separate rational
programs. The analytic contact principle, the lattice transfer realization,
and the passage to the thermodynamic envelope are mathematical inputs.
-/

namespace AngularPressure

/-- The volume multiplier for the new long period in orthonormal coordinates. -/
theorem cover_area {t b L k c : ℝ}
    (h : t + b ≠ 0) (hc : c ^ 2 = 2) :
    ((t + b) / c) * (c * k * L * t / (t + b)) = k * L * t := by
  have hn : c ≠ 0 := by intro e; rw [e] at hc; norm_num at hc
  field_simp
  ring

/-- Change of variables in the radial penalty at a maximum. -/
theorem weight_ratio {r R ρ : ℝ} (hr : 0 < r) (hR : 0 < R) (hp : 0 < ρ) :
    (1 / (r * ρ) + 1 / R) / (1 / r + 1 / R) =
      1 - R / (r + R) + R / (r + R) / ρ := by
  have hd : 0 < 1 / r + 1 / R := by positivity
  have he : 0 < r + R := by positivity
  field_simp
  ring

/-- Subtract the two pole terms before integrating by parts. -/
theorem kernel_difference {a d y : ℝ} (ha : 0 < a) (hd : d < a)
    (hy : d ≤ y) (hd0 : 0 ≤ d) (hn : y ≠ a) :
    (a-d)^2 / ((a-y)*(a+y-2*d)) - (1-d/a)* (a^2/((a-y)*(a+y))) =
      (a-d)*d / ((a+y)*(a+y-2*d)) := by
  have h1 : a - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have h2 : 0 < a + y - 2*d := by linarith
  have h3 : 0 < a + y := by linarith
  field_simp
  ring

/-- Cancellation at the inner endpoint of the comparison. -/
theorem kernel_endpoint {a d : ℝ} (hd : d < a) (hd0 : 0 ≤ d) :
    (1-d/a)*(a^2/((a-d)*(a+d))) + (a-d)*d / ((a+d)*(a-d)) = 1 := by
  have h1 : 0 < a - d := by linarith
  have h2 : 0 < a + d := by linarith
  have ha : 0 < a := by linarith
  field_simp
  ring

/-- Kernel in the angular variable v = u², at s = cos² θ. -/
theorem kernel_sphere {s v : ℝ} (h : s ≠ v) :
    s * (1-v) / (s-v) = s + s * (1-s) / (s-v) := by
  have he : s - v ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- The principal value of the constant mode vanishes under arcsine
weight. Subtraction of the divided difference then has this sign. -/
theorem arcsine_sign {s ν π D I : ℝ} (hn : 0 < ν)
    (hs : ν^2 = 1 - s) (hi : I = -(π/2)*D) :
    1 - s * (1-s) * I / ν = 1 + (π/2)*s*ν*D := by
  rw [hi, ← hs]
  field_simp
  ring

/-- First mode dominates even if every higher mode has the adverse sign. -/
theorem first_mode {a u r : ℝ} (ha : 2/3 ≤ a) (hu : 0 < u)
    (h : -(1+a)*u*(391648/1000000) ≤ r) :
    0 < 2*(971913/1000000)*a*u + r := by
  linarith only [h, hu, mul_le_mul_of_nonneg_right ha hu.le]

/-- A finite Bernstein sign certificate implies the strict pointwise
bound for any convex weights, including at endpoints of the interval. -/
theorem certificate {ι : Type*} (s : Finset ι) (R W p : ι → ℝ)
    (B b : ℝ) (hb : b ≤ B)
    (hW : ∀ i ∈ s, W i ≤ 0)
    (hR : ∀ i ∈ s, R i + b * W i < 0)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * R i) + B * (∑ i ∈ s, p i * W i) < 0 := by
  have hneg (i : ι) (hi : i ∈ s) : R i + B * W i < 0 :=
    lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonpos_right hb (hW i hi)) _)
      (hR i hi)
  have hpos : ∃ i ∈ s, 0 < p i := by
    by_contra! h
    have hsum := Finset.sum_nonpos h
    linarith
  obtain ⟨i, hi, hi'⟩ := hpos
  have hh : ∑ j ∈ s, p j * (R j + B * W j) < ∑ _j ∈ s, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (hp j hj) (hneg j hj).le)
      ⟨i, hi, mul_neg_of_pos_of_neg hi' (hneg i hi)⟩
  simp only [Finset.sum_const_zero, mul_add, Finset.sum_add_distrib] at hh
  rw [Finset.mul_sum]
  simpa only [mul_left_comm B] using hh

/-- The integer power comparison avoids approximate evaluation of a root. -/
theorem cap_power : (4096 : ℕ) * 300^2500 < 301^2500 := by
  decide +kernel

/-- Combining the two sector estimates contradicts a nonnegative
normal derivative at a point of contact. -/
theorem no_contact {J L η κ C d : ℝ} (hj : J ≤ -(43/10000))
    (hl : L ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1/2500)
    (hk : 1 - 3/8192 ≤ κ) (hc : C ≤ 301/300)
    (hd : d ≤ κ * ((1-η)*J + η*L) + C - κ)
    (hcontact : 0 ≤ d) : False := by
  have hmix : (1-η)*J + η*L ≤ -(43/10000)+(1/2500)*(1+43/10000) := by
    linarith only [he', mul_le_mul_of_nonneg_left hj
      (show 0 ≤ 1 - η by linarith only [he']),
      mul_le_mul_of_nonneg_left hl he]
  have hmix' := mul_le_mul_of_nonneg_left hmix
    (show 0 ≤ κ by linarith only [hk])
  linarith only [hmix', hk, hc, hd, hcontact]

end AngularPressure

#print axioms AngularPressure.cover_area
#print axioms AngularPressure.weight_ratio
#print axioms AngularPressure.kernel_difference
#print axioms AngularPressure.kernel_endpoint
#print axioms AngularPressure.kernel_sphere
#print axioms AngularPressure.arcsine_sign
#print axioms AngularPressure.first_mode
#print axioms AngularPressure.certificate
#print axioms AngularPressure.cap_power
#print axioms AngularPressure.no_contact
