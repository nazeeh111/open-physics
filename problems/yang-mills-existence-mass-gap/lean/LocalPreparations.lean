import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Finite algebra behind the local preparation estimates. The variables are
normalized by the bound C on the energy commutator, so x = a/C and
b = β s C. The analytic, spectral, entropy and limiting inputs of the
article remain outside this verification.
-/

namespace LocalPreparations

/-- The response remainder is bounded by eight thirds times t cubed.
Here y is the signed difference oriented by the derivative at zero. -/
theorem response (x t y : ℝ) (ht : 0 ≤ t) (hc : 4*t^2 ≤ x)
    (hl : 2*x*t - 8*t^3/3 ≤ y) (hu : y ≤ 2*x*t + 8*t^3/3) :
    4*x*t/3 ≤ y ∧ y ≤ 8*x*t/3 := by
  have h := mul_nonneg (sub_nonneg.mpr hc) ht
  constructor <;> nlinarith only [hl, hu, h]

/-- Mutual information after the quadratic binary-entropy estimate. -/
theorem bit_information (x t d i : ℝ) (ht : 0 ≤ t) (hc : 4*t^2 = x)
    (hd : 2*x*t/3 ≤ d) (hi : d^2/2 ≤ i) : x^3/18 ≤ i := by
  have hx : 0 ≤ x := by nlinarith only [hc, sq_nonneg t]
  have hx' : 0 ≤ 2*x*t/3 := by nlinarith only [mul_nonneg hx ht]
  have h := mul_nonneg (sub_nonneg.mpr hd)
    (add_nonneg (hx'.trans hd) hx')
  nlinarith only [hi, h, congrArg (fun u => x^2*u) hc]

/-- e denotes the averaged energy change in units s C. -/
theorem bit_energy (x t e : ℝ) (hc : 4*t^2 = x)
    (he : e ≤ 2*x*t^2/3) : e ≤ x^2/6 := by
  nlinarith only [he, congrArg (fun u => x*u) hc]

theorem thermal_gain (x b i e : ℝ) (hb : 0 ≤ b) (hc : 6*b ≤ x)
    (hi : x^3/18 ≤ i) (he : e ≤ x^2/6) : x^3/36 ≤ i-b*e := by
  nlinarith only [hi, mul_nonneg hb (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x)]

theorem nuclear_gain (x b i e : ℝ) (hb : 0 ≤ b) (hc : 12*b ≤ x)
    (hi : x^3/18 ≤ i) (he : e ≤ x^2/6) : x^3/72 ≤ i/2-b*e := by
  nlinarith only [hi, mul_nonneg hb (sub_nonneg.mpr he),
    mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x)]

/-- Algebra after integrating the derivative of the spectral envelope. -/
theorem missed_scales (U N E A B c δ : ℝ) (hN : 3 < N)
    (hder : 3*U + (N-3)*E ≤ A-B)
    (hA : A ≤ c) (hB : -(5+δ)*U ≤ B) :
    E ≤ ((2+δ)*U+c)/(N-3) := by
  apply (le_div_iff₀ (sub_pos.mpr hN)).mpr
  nlinarith only [hder, hA, hB]

#print axioms response
#print axioms bit_information
#print axioms bit_energy
#print axioms thermal_gain
#print axioms nuclear_gain
#print axioms missed_scales

end LocalPreparations
