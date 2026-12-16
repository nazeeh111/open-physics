import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite implications in Spatial translation estimates for additive observables
on Wilson strips. The path laws, analytic bounds and spectral comparison
remain in the manuscript.
-/

namespace TranslatedStrip

section Algebra

variable {R : Type*} [CommRing R]

/-- The cancellation at neighboring vertices, before imposing boundary values. -/
theorem telescope (x : R) (f b : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, (b i + x*f i - f i - b (i+1))) =
      (x-1)*(∑ i ∈ Finset.range n, f i) + b 0 - b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- The edge expression when the selected sign is negative. -/
def negative (x a c : R) : R := (1+x)*a-x*c

/-- Both edge signs are positive. -/
theorem plus_plus (x a b c d : R) :
    c-a+x*b-d = (c+x*b)-(a+d) := by ring

/-- Both edge signs are negative. The right two-input shift is b/x. -/
theorem minus_minus (x a b c d e : R) (he : x*e=b) :
    negative x a c-a+x*b-negative x b d = -x*((c+e)-(a+d)) := by
  unfold negative
  rw [← he]
  ring

/-- Opposite signs give a forward shift of the single site. -/
theorem plus_minus (x a b c d : R) :
    c-a+x*b-negative x b d = (c+x*d)-(a+b) := by
  unfold negative
  ring

/-- The other opposite pair gives a backward shift of the single site. -/
theorem minus_plus (x a b c d e : R) (he : x*e=d) :
    negative x a c-a+x*b-d = -x*((c+e)-(a+b)) := by
  unfold negative
  rw [← he]
  ring

end Algebra

/-- Neighboring minima extract a common Bernoulli part. -/
theorem minima (a b c δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : δ ≤ 1) (h : δ*a ≤ b+c) :
    δ*a ≤ min a b + min a c ∧ min a b + min a c ≤ 2*a := by
  have hda : δ*a ≤ a := by nlinarith
  constructor
  · rcases le_total a b with h1 | h1
    · rw [min_eq_left h1]
      exact hda.trans (le_add_of_nonneg_right (le_min ha hc))
    · rw [min_eq_right h1]
      rcases le_total a c with h2 | h2
      · rw [min_eq_left h2]
        exact hda.trans (le_add_of_nonneg_left hb)
      · rw [min_eq_right h2]
        exact h
  · linarith only [min_le_left a b, min_le_left a c]

/-- The factor at parameter one half after extracting the Bernoulli part. -/
theorem half_factor (k u v δ : ℝ) (h : u+v=k) (hl : δ*k≤2*u) :
    v+u/2 ≤ (1-δ/4)*k := by
  linarith

/-- A product of two geometric comparisons gives the paired comparison. -/
theorem geometric (a b c d w z δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hδ : 0 ≤ δ)
    (h1 : δ*w^2 ≤ 2*a*b) (h2 : δ*z^2 ≤ 2*c*d) :
    δ*(w*z) ≤ a*c+b*d := by
  have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hs : (δ*(w*z))^2 ≤ (a*c+b*d)^2 := by
    linarith only [hprod, sq_nonneg (a*c-b*d)]
  apply le_of_not_gt
  intro hgt
  have hsum : 0 < δ*(w*z)+(a*c+b*d) := by
    linarith only [hgt, show 0 ≤ a*c+b*d by positivity]
  linarith only [hs, mul_pos (sub_pos.mpr hgt) hsum]

/-- The reverse test with exchanged endpoints is itself a geometric bound. -/
theorem exchanged (a b w δ : ℝ) :
    δ*(w*w) ≤ a*b+b*a ↔ (δ/2)*w^2 ≤ a*b := by
  constructor <;> intro h <;> linarith

/-- Scalar part of the contraction after subtraction of the row mean. -/
theorem contraction (p q r v : ℝ)
    (hq : p ≤ q) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : v*q*r^2 ≤ (r+2)^2*(q-p)) :
    9*p ≤ (9-v*r^2)*q := by
  have h2 : (r+2)^2 ≤ 9 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq)
  linarith only [h,h3]

/-- Summing covariances of terms on consecutive triples. -/
theorem lag_cost (r s : ℝ) (hr : 0 ≤ r) (h1 : r < 1)
    (hs : 0 < s) (h : s ≤ 1-r^2) :
    5+2*r/(1-r) ≤ 10/s := by
  have hp : 0 < 1-r := by linarith
  have hs2 : s ≤ 2*(1-r) := by nlinarith [sq_nonneg (1-r)]
  have hcalc : 5+2*r/(1-r) = (5*(1-r)+2*r)/(1-r) := by
    field_simp
  rw [hcalc]
  apply (div_le_div_iff₀ hp hs).mpr
  linarith only [hs2, mul_nonneg hr hs.le]

/-- Comparing two branches with the same exterior. -/
theorem branch (x y m : ℝ) :
    (x-y)^2 ≤ 2*((x-m)^2+(y-m)^2) := by
  linarith only [sq_nonneg (x+y-2*m)]

/-- The elementary fourth-order character loss in the adaptive comparison. -/
theorem adaptive_loss (v δ a w b : ℝ)
    (hv : 0 < v) (hd : 0 < δ)
    (h1 : v*δ*(v*w) ≤ 90*a) (h2 : δ^2*a ≤ 64*b) :
    w ≤ 5760*b/(v^2*δ^3) := by
  apply (le_div_iff₀ (by positivity : 0 < v^2*δ^3)).mpr
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg δ), h2]

/-- The improvement when all signs agree. -/
theorem common_loss (v δ a w b : ℝ)
    (hv : 0 < v) (hd : 0 < δ)
    (h1 : v*δ*(v*w) ≤ 90*a) (h2 : δ*a ≤ 4*b) :
    w ≤ 360*b/(v^2*δ^2) := by
  apply (le_div_iff₀ (by positivity : 0 < v^2*δ^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left h1 hd.le, h2]

/-- The total charge of cubic interval lengths for bounded overlap. -/
theorem length_cost (r t b : ℝ) (l : ℕ → ℝ) (n : ℕ)
    (h0 : ∀ i, 0 ≤ l i) (hr : ∀ i, l i ≤ r)
    (h : (∑ i ∈ Finset.range n, l i) ≤ b*t) :
    (∑ i ∈ Finset.range n, (l i)^3) ≤ r^2*(b*t) := by
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.range k, r^2*l i) = r^2*(∑ i ∈ Finset.range k, l i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, mul_add]
  calc
    _ ≤ ∑ i ∈ Finset.range n, r^2*l i := by
      apply Finset.sum_le_sum
      intro i _
      have hs : (l i)^2 ≤ r^2 := by nlinarith [h0 i, hr i]
      linarith only [mul_le_mul_of_nonneg_right hs (h0 i)]
    _ = r^2*(∑ i ∈ Finset.range n, l i) := hsum n
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg r)

#print axioms telescope
#print axioms plus_plus
#print axioms minus_minus
#print axioms plus_minus
#print axioms minus_plus
#print axioms minima
#print axioms half_factor
#print axioms geometric
#print axioms exchanged
#print axioms contraction
#print axioms lag_cost
#print axioms branch
#print axioms adaptive_loss
#print axioms common_loss
#print axioms length_cost

end TranslatedStrip
