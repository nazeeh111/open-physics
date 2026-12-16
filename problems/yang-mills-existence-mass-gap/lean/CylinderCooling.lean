import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Auxiliary estimates in "Propagation speed and thermal entropy on Wilson cylinders".
These statements cover finite sums and the classical twice-differentiable
case of the pressure argument. The operator limits and thermal identities
remain hypotheses in the manuscript.
-/
namespace CylinderCooling

/-- Vanishing of the Euclidean second derivative forces transitions
between unequal energies to vanish. The sum is over the energy pairs. -/
theorem no_transitions {ι : Type} [Fintype ι]
    (w gap amplitude : ι → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∑ i, w i * (gap i)^2 * (amplitude i)^2 = 0)
    (i : ι) (hi : gap i ≠ 0) :
    amplitude i = 0 := by
  have hz : w i * (gap i)^2 * (amplitude i)^2 ≤ 0 := by
    rw [← h]
    apply Finset.single_le_sum _ (Finset.mem_univ i)
    intro j _
    have hj := hw j
    positivity
  by_contra he
  have hwi := hw i
  exact (not_lt.mpr hz) (by positivity)

/-- Nonnegative response Fourier coefficients permit the even
harmonics to be dropped. The positive part has mass at most D²/8. -/
theorem response_sum {ι : Type} [Fintype ι] (w p f d : ι → ℝ)
    (X D cost : ℝ) (hx : 0 ≤ X)
    (hpos : ∀ i, 0 ≤ p i) (hw : ∀ i, w i ≤ p i)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 2 * (X + d i))
    (hmass : ∑ i, p i ≤ D^2/8)
    (hcost : ∑ i, p i * d i ≤ cost/2) :
    ∑ i, w i * f i ≤ (D^2/4) * X + cost := by
  calc
    _ ≤ ∑ i, (p i * (2 * X) + 2 * (p i * d i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_right (hw i) (hf i)).trans (by
          linarith only [mul_le_mul_of_nonneg_left (hb i) (hpos i)])
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        linarith only [mul_le_mul_of_nonneg_right hmass hx, hcost]

/-- Derivatives of an additive scalar shift cancel in the mixed
susceptibility with the displayed correction. -/
theorem crossed_derivatives (t L A Ft FL FtL dt dL : ℝ)
    (ht : 0 < t) (hl : 0 < L) (ha : 0 < A) :
    -(FtL/(t*A) - FL/(t^2*A) - dt)
      - (L/t) * (-FtL/(L*A) + Ft/(L^2*A) + dL)
    = FL/(t^2*A) - Ft/(t*L*A) + dt - (L/t)*dL := by
  field_simp
  ring

/-- Relating the crossed identity to the two first derivatives
sets the derivative of the perimeter correction equal in both slots. -/
theorem perimeter (t L base dt dL et eL : ℝ) (ht : 0 < t)
    (h : t * (base + dt - (L/t)*dL) = t*base + eL - et) :
    et + t*dt = eL + L*dL := by
  field_simp at h
  linarith only [h]

/-- A nonscalar correction needs only one combined sign estimate
and a separate upper bound on its curvature error. -/
theorem error_budget (X Y heat ward e₁ e₂ a cost : ℝ)
    (hx : X = heat + e₁) (hy : Y = ward + e₂)
    (h : Y ≤ (1+a)*X + cost) :
    ward ≤ (1+a)*heat + cost + (e₁-e₂) + a*e₁ := by
  rw [hx, hy] at h
  linarith only [h]

/-- Classical differentiable case of the cooling comparison.
The article also treats convex profiles with singular second derivatives. -/
theorem cooling_antitone (φ d dd : ℝ → ℝ) (t₀ : ℝ)
    (h₁ : ∀ t ∈ Set.Ioi t₀, HasDerivAt φ (d t) t)
    (h₂ : ∀ t ∈ Set.Ioi t₀, HasDerivAt d (dd t) t)
    (h : ∀ t ∈ Set.Ioi t₀, φ t - t * d t ≤ t^2 * dd t) :
    AntitoneOn (fun t => t * (φ t - t * d t)) (Set.Ioi t₀) := by
  have hder (t : ℝ) (ht : t ∈ Set.Ioi t₀) :
      HasDerivAt (fun s => s * (φ s - s * d s))
        (φ t - t * d t - t^2 * dd t) t := by
    convert (hasDerivAt_id' t).mul
      ((h₁ t ht).sub ((hasDerivAt_id' t).mul (h₂ t ht))) using 1
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi t₀)
      (f' := fun t => φ t - t * d t - t^2 * dd t)
  · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt
  · exact fun t ht => sub_nonpos.mpr (h t (interior_subset ht))

end CylinderCooling

#print axioms CylinderCooling.no_transitions
#print axioms CylinderCooling.response_sum
#print axioms CylinderCooling.crossed_derivatives
#print axioms CylinderCooling.perimeter
#print axioms CylinderCooling.error_budget
#print axioms CylinderCooling.cooling_antitone
