import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar energy estimates used in "Energy bounds for local observables
and relaxation to the vacuum". The commutator curvature bound and the
Fourier inversion estimate are analytic inputs. All constants in the
three-dimensional conclusion are independent of a dimension of a
local Hilbert space or multiplicity of an energy band.
-/
noncomputable section
namespace LocalEnergy

/-- Nonnegativity on the entire orbit bounds a directional derivative.
The limit case of zero curvature is included. -/
theorem orbit {e d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ e + d*t + c*t^2/2) :
    d^2 ≤ 2*c*e := by
  rcases hc.eq_or_lt with h0|h0
  · subst c
    by_cases hd : d = 0
    · simp [hd]
    have hh := h ((-e-1)/d)
    rw [mul_div_cancel₀ _ hd] at hh
    linarith
  have hh := h (-d/c)
  have val : e + d*(-d/c) + c*(-d/c)^2/2 = (2*c*e-d^2)/(2*c) := by
    field_simp
    ring
  rw [val, le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem generators {e ep em p m c : ℝ}
    (hc : 0 ≤ c) (he : ep + em ≤ 2*e)
    (hp : ∀ t : ℝ, 0 ≤ ep + p*t + c*t^2/2)
    (hm : ∀ t : ℝ, 0 ≤ em + m*t + c*t^2/2) :
    ((p-m)/2)^2 ≤ 2*e*c ∧ ((p+m)/2)^2 ≤ 2*e*c := by
  have ex := mul_le_mul_of_nonneg_right he hc
  have u := orbit hc hp
  have v := orbit hc hm
  constructor
  · linarith only [ex,u,v,sq_nonneg (p+m)]
  · linarith only [ex,u,v,sq_nonneg (p-m)]

theorem absorb {norm orig r e : ℝ} (ho : 0 ≤ orig)
    (hr : e*r ≤ 1/4) (h : orig - norm ≤ 2*e*r*orig) :
    orig ≤ 2*norm := by
  linarith only [h,mul_le_mul_of_nonneg_right hr ho]

/-- Squared version of the three spatial component bounds after
the derivative and Fourier estimates. -/
theorem three_spatial {e r g f a : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hd : g^2 ≤ 7680*Real.pi*e*r^2)
    (hf : f^2*Real.pi^2 ≤ e*g^2)
    (ha : a ≤ f+2*e*r) :
    a ≤ 52*e*r := by
  have pp := Real.pi_pos
  have pe : (7680 : ℝ) ≤ 2500*Real.pi := by
    linarith only [Real.pi_gt_three, Real.pi_gt_d20]
  have hg := mul_le_mul_of_nonneg_left hd he
  have hp := mul_le_mul_of_nonneg_right pe
      (by positivity : 0 ≤ Real.pi * e^2 * r^2)
  have ht : f^2 * Real.pi^2 ≤ (50*e*r)^2 * Real.pi^2 := by
    linarith only [hg,hp,hf]
  have hh := le_of_mul_le_mul_right ht (pow_pos pp _)
  by_contra! H
  have hs : 50*e*r < f := by linarith
  exact (not_lt.mpr hh) (pow_lt_pow_left₀ hs (by positivity) (by decide))

/-- Cauchy bound on components paired against the entire lower band. -/
theorem dyadic_weight {ι : Type*} (S : Finset ι) (c d : ι → ℝ)
    {e r : ℝ} (hc : ∑ i ∈ S, c i ^ 2 ≤ 3)
    (hd : ∑ i ∈ S, d i ^ 2 ≤ e*r) :
    (∑ i ∈ S, c i * d i)^2 ≤ 3*e*r := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S c d
  calc
    _ ≤ (∑ i ∈ S, c i ^ 2)*(∑ i ∈ S, d i ^ 2) := h
    _ ≤ 3*(e*r) := mul_le_mul hc hd (by positivity) (by norm_num)
    _ = 3*e*r := by ring

#print axioms orbit
#print axioms generators
#print axioms absorb
#print axioms three_spatial
#print axioms dyadic_weight
end LocalEnergy
