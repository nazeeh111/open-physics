import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar identities and order arguments for conditional predictions along
a path. Conditional independence and the stochastic calculus are analytic
inputs. All norm variables in the three-square identity are squared norms. -/
namespace PairedWalls

theorem residual_decomposition (η A R Z : ℝ) (h : R + Z = A) :
    (R - 2 * η * A + η^2 * (1 - η)) +
        (Z - 2 * (1 - η) * A + (1 - η)^2 * η) = η * (1 - η) - A := by
  rw [← h]
  ring

theorem observation_square {η v : ℝ} (hη : 0 < η) (hv : 0 < v)
    (w u : ℝ) :
    w^2/v + u^2/η - (w+u)^2/(v+η) =
       (η*w - v*u)^2/(η*v*(v+η)) := by
  have hp : 0 < v + η := by positivity
  field_simp
  ring

theorem terminal_bound {η A Q R Z D : ℝ} (hη : 0 < η)
    (hr : 0 ≤ R) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (hs : η * (1 - η) - A = R + Z)
    (hi : Q + A/η + Real.log η = D) :
    η - 1 - Real.log η ≤ Q := by
  have hA : A/η ≤ 1-η := by
    apply (div_le_iff₀ hη).mpr
    linarith only [hs, hr, hz]
  linarith only [hi, hd, hA]

theorem unequal_pair {r a b : ℝ} (hr : 0 ≤ r) :
    (2 - a - b)/(2*(1+r)) =
      (1-r)/(1+r) - (a + b - 2*r)/(2*(1+r)) := by
  have h : 0 < 1+r := by linarith
  field_simp
  ring

theorem kinetic_split {c : ℝ} (hc : 0 < c) (β z x y : ℝ) :
    β*z + c*x + y/c - β/2 * (c^2 + 2*z + 1/c^2) =
         c*x + y/c - β/2 * (c^2 + 1/c^2) := by
  field_simp
  ring

/-- Expansion of the bridge precision as the sum of a difference
and a sum energy, with the required boundary correction. -/
theorem precision_edge {r : ℝ} (hr : 0 < r) (hu : r < 1) (x y : ℝ) :
    (y-r*x)^2/(1-r^2) + (x^2-y^2)/2 =
      (1+r)*(x-y)^2/(4*(1-r)) + (1-r)*(x+y)^2/(4*(1+r)) := by
  have ha : 0 < 1-r := by linarith
  have hb : 0 < 1+r := by linarith
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  field_simp
  ring

theorem alternating_sign {ι : Type*} (I : Finset ι)
    (w x d : ι → ℝ) (hs : ∀ i ∈ I, (w i)^2 = 1) :
    ∑ i ∈ I, d i * (w i * x i)^2 = ∑ i ∈ I, d i * x i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow, hs i hi, one_mul]

theorem half_weights {η z y K L : ℝ} (hk : 0 < K) (hl : 0 ≤ L)
    (hd : η * y ≤ z) (ha : z ≤ L)
    (hc : K^2 ≤ y * (1+L)) :
    η ≤ L*(1+L)/K^2 := by
  apply (le_div_iff₀ (by positivity : 0 < K^2)).mpr
  by_cases h : 0 ≤ η
  · have h₁ := mul_le_mul_of_nonneg_left hc h
    have h₂ := mul_le_mul_of_nonneg_right (hd.trans ha)
      (by linarith : 0 ≤ 1+L)
    linarith only [h₁,h₂]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg K)).trans
      (by positivity : 0 ≤ L * (1+L))

theorem critical_response {η x N : ℝ} (hn : 0 < N)
    (hb : η ≤ N*x*(1+N*x)/N^2) :
    η ≤ x^2 + x/N := by
  calc
    η ≤ N*x*(1+N*x)/N^2 := hb
    _ = x^2 + x/N := by field_simp; ring

theorem perron_quotient {ρ c : ℝ} (hp : 0 < c)
    (hr : 0 < ρ) (ht : ρ < 1) :
    (c/(1+ρ))/(c/(1-ρ)) = (1-ρ)/(1+ρ) := by
  have ha : 0 < 1+ρ := by linarith
  have hb : 0 < 1-ρ := by linarith
  field_simp
  ring

theorem perron_constant_test {L X K : ℝ} (hl : 0 < L)
    (hx : 0 < X) (hc : K^2 ≤ L*X) :
    (1+L)/(1+X) ≤ L*(1+L)/(K^2+L) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1+L)]

theorem gaussian_precision {ρ : ℝ} (hr : 0 < ρ) (ht : ρ < 1) :
    1 / (1 + 2*ρ/(1-ρ)) = (1-ρ)/(1+ρ) := by
  have ha : 0 < 1+ρ := by linarith
  have hb : 0 < 1-ρ := by linarith
  rw [show 1 + 2*ρ/(1-ρ) = (1+ρ)/(1-ρ) by field_simp; ring]
  rw [one_div, inv_div]

end PairedWalls

#print axioms PairedWalls.residual_decomposition
#print axioms PairedWalls.observation_square
#print axioms PairedWalls.terminal_bound
#print axioms PairedWalls.unequal_pair
#print axioms PairedWalls.kinetic_split
#print axioms PairedWalls.precision_edge
#print axioms PairedWalls.alternating_sign
#print axioms PairedWalls.half_weights
#print axioms PairedWalls.critical_response
#print axioms PairedWalls.perron_quotient
#print axioms PairedWalls.perron_constant_test
#print axioms PairedWalls.gaussian_precision
