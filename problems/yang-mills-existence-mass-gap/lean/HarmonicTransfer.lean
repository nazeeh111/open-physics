import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite algebra in Harmonic coordinates for powers of the Wilson transfer.
The analytic, probability and continuum statements are outside this file.
-/
namespace HarmonicTransfer

section Links
variable {G : Type*} [Group G]

/-- Solving for the next vertex frame realizes the prescribed time link. -/
theorem nextFrame (g b noise center : G) :
    g * b * ((noise * center)⁻¹ * g * b)⁻¹ = noise * center := by
  group

/-- The two side transports of a rectangle are compared in one frame. -/
theorem rectangleFrame (g k l r a b c d : G) :
    (g * a * k⁻¹) * (k * b * l⁻¹) * (r * c * l⁻¹)⁻¹ * (g * d * r⁻¹)⁻¹ =
       g * (a*b*c⁻¹*d⁻¹) * g⁻¹ := by
  group
end Links

section Sums

/-- A weighted identity on a time interval, with both boundary values retained. -/
theorem timeEnergy (y : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    (∑ i ∈ Finset.range n, (y (i+1) - r*y i)^2) =
      r * (∑ i ∈ Finset.range n, (y (i+1) - y i)^2) +
        (1-r)^2 * (∑ i ∈ Finset.range n, (y i)^2) +
        (1-r) * ((y n)^2 - (y 0)^2) := by
  have ht : (∑ i ∈ Finset.range n, ((y (i+1))^2 - (y i)^2)) =
      (y n)^2 - (y 0)^2 :=
    Finset.sum_range_sub (fun j => (y j)^2) n
  rw [← ht, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- The longitudinal minimum on the linear constraint by completion of squares. -/
theorem longitudinalMinimum (a b w : ℕ → ℝ) (n : ℕ) (k c : ℝ)
    (constraint : (∑ i ∈ Finset.range n, w i * (a i - k * b i)) =
      c * (1+k^2) * ∑ i ∈ Finset.range n, (w i)^2) :
    (∑ i ∈ Finset.range n, ((a i)^2 + (b i)^2)) =
      c^2 * (1+k^2) * (∑ i ∈ Finset.range n, (w i)^2) +
      ∑ i ∈ Finset.range n, ((a i - c*w i)^2 + (b i + k*c*w i)^2) := by
  have orth : (∑ i ∈ Finset.range n, (w i*(a i-k*b i)-c*(1+k^2)*(w i)^2)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, constraint, sub_self]
  calc
    _ = (∑ i ∈ Finset.range n, (c^2*(1+k^2)*(w i)^2 +
          ((a i-c*w i)^2+(b i+k*c*w i)^2))) +
          2*c*(∑ i ∈ Finset.range n, (w i*(a i-k*b i)-c*(1+k^2)*(w i)^2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      rw [orth, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
end Sums

section Cubic
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open scoped RealInnerProductSpace

/-- The symmetric polarization used by the two-source normal map. -/
theorem polDifference (B : E →ₗ[ℝ] E →ₗ[ℝ] H)
    (symm : ∀ x y, B x y = B y x) (x u : E) :
    B (x+u) (x-u) = B x x - B u u := by
  rw [map_add, LinearMap.add_apply, map_sub, map_sub, symm u x]
  abel

/-- Both sources contribute to the cubic correction at the boundary extension. -/
theorem cubicDifference (B : E →ₗ[ℝ] E →ₗ[ℝ] H)
    (symm : ∀ x y, B x y = B y x) (D : E →ₗ[ℝ] H) (x u : E) :
    ⟪D (x-u), B x x⟫ + ⟪D u, B (x+u) (x-u)⟫ =
      ⟪D x, B x x⟫ - ⟪D u, B u u⟫ := by
  rw [polDifference B symm, map_sub, inner_sub_left, inner_sub_right]
  ring

/-- Exact normal square with the sign of the remaining fourth-order term. -/
theorem normalEnergy (x z u h : H) (s t : ℝ)
    (eqn : x+z = u+h) (orth : ⟪u,h⟫ = 0)
    (source : ⟪x,z⟫ = s-t) :
    ‖x‖^2/2 + s = ‖u‖^2/2 + ‖h‖^2/2 + t - ‖z‖^2/2 := by
  have he := congrArg (fun a : H => ‖a‖^2) eqn
  change ‖x+z‖^2 = ‖u+h‖^2 at he
  rw [norm_add_sq_real, norm_add_sq_real, orth, source] at he
  linarith only [he]

/-- The four pairings leave only the mixed harmonic energy. -/
theorem mixedEnergy (a b c d : H) :
    (‖a+c‖^2 + ‖b+d‖^2 - ‖b+c‖^2 - ‖a+d‖^2)/2 = ⟪a-b,c-d⟫ := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real,
      inner_sub_left, inner_sub_right, inner_sub_right]
  ring
end Cubic

/-- Closure of the coupled straight-sum and frequency bounds. -/
theorem coupled (x y b k l u : ℝ) (hb : 0 ≤ b) (hy : 0 ≤ y) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (a : x ≤ k*(b+u*y))
    (c : y ≤ l*(x+b+u*y)) (small : 2*(k+1)*l*u ≤ 1) :
    y ≤ 2*l*(k+1)*b ∧ x ≤ 2*k*b := by
  have h1 := mul_le_mul_of_nonneg_left a hl
  have h2 := mul_le_mul_of_nonneg_right small hy
  have h3 : y ≤ 2*l*(k+1)*b := by linarith only [h1, h2, c]
  have h4 := mul_le_mul_of_nonneg_left h3 hu
  have h5 := mul_le_mul_of_nonneg_right small hb
  have h6 : b+u*y ≤ 2*b := by linarith only [h4,h5]
  exact ⟨h3, a.trans ((mul_le_mul_of_nonneg_left h6 hk).trans_eq (by ring))⟩

/-- Adding a positive harmonic quadratic after the local Hessian estimate. -/
theorem convexAdjustment (r h u t c : ℝ) (hc : c ≤ t)
    (hr : -c * (h^2+u^2) ≤ r) :
    0 ≤ t*h^2+r+c*u^2 := by
  linarith only [hr, mul_le_mul_of_nonneg_right hc (sq_nonneg h)]

/-- Scalar implication of comparison to the ground projection at one power. -/
theorem powerLoss (m : ℕ) (r a : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    : r^m ≤ 1-a → a ≤ (m:ℝ)*(1-r) := by
  have est : 1-r^m ≤ (m:ℝ)*(1-r) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have lower : r^m ≤ 1 := pow_le_one₀ hr hr'
      have hh := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr lower)
      linarith only [ih, hh]
  intro hp
  linarith only [est, hp]

#print axioms nextFrame
#print axioms rectangleFrame
#print axioms timeEnergy
#print axioms longitudinalMinimum
#print axioms polDifference
#print axioms cubicDifference
#print axioms normalEnergy
#print axioms mixedEnergy
#print axioms coupled
#print axioms convexAdjustment
#print axioms powerLoss

end HarmonicTransfer
