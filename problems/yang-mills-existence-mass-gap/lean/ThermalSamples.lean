import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Checks of the exponents and transfer energy comparisons in Euclidean
time samples for a signed thermal rate. The analytic continuation,
convex representation and Wilson matching are separate arguments.
-/

noncomputable section
namespace ThermalSamples

/-- Combining one monomial with the shift at the midpoint. -/
theorem shift (L j d x T : ℝ) :
    -L*(x-T)-j*d*(x-T) = (L+j*d)*T-(L+j*d)*x := by ring

/-- Available room in the periodic trace at the largest sampled lag. -/
theorem room {P L n d : ℝ} (hl : P/4 ≤ L) (hd : n*d ≤ P/4) :
    L+n*d ≤ 2*L := by linarith

/-- Exponential gain from the scale selected by the magnitude of y. -/
theorem inner_group {c m D y : ℝ} (hD : 0 ≤ D)
    (hy : y ≤ 8*D) (hc : 4 ≤ c*m) :
    y ≤ 2*c*m*D := by
  nlinarith only [hy, mul_le_mul_of_nonneg_right hc hD]

/-- Positive tail after the full growth allowance. -/
theorem positive_tail {P L y : ℝ} (hp : 0 ≤ P)
    (hL : P/4 ≤ L) (hy : 0 ≤ y) :
    -L*y+P*y/128 ≤ -P*y/8 := by
  nlinarith only [mul_le_mul_of_nonneg_right hL hy, mul_nonneg hp hy]

/-- Negative tail after moving to the reverse endpoint. -/
theorem negative_tail {P L y T : ℝ} (hp : 0 ≤ P)
    (hL : P/4 ≤ L) (hy : 0 ≤ y) (ht : 16*T ≤ y) :
    L*(-y+2*T)+P*y/128 ≤ -P*y/8 := by
  have hL0 : 0 ≤ L := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left ht hL0,
    mul_le_mul_of_nonneg_right hL hy, mul_nonneg hp hy]

/-- The forward cone permits p=-e when the difference is nonnegative. -/
theorem pair_cone {K x : ℝ} (hk : 0 ≤ K) (hx : 0 ≤ x) :
    let e := max 0 ((K-x)/2)
    |K-e| ≤ e+x := by
  dsimp
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_max_right (0 : ℝ) ((K-x)/2)]

/-- The reversed energy always differs by x. -/
theorem reverse_energy (K x : ℝ) :
    max (max 0 x) ((K+x)/2) = max (max 0 (-x)) ((K-x)/2)+x := by
  rw [← max_add_add_right, ← max_add_add_right]
  simp only [zero_add, neg_add_cancel]
  rw [max_comm x 0]
  congr 1
  ring

/-- Two orientations of the same spatial pair exchange the time endpoints. -/
theorem reverse_weight (P t E x s : ℝ) :
    -P*(E+x)+(2*t+s)*x = -P*E-2*t*x-(P-4*t-s)*x := by ring

/-- The second slit absorbs at most one quarter of the desired estimate. -/
theorem absorb {a b r X : ℝ} (hr : r ≤ 1/4)
    (hX : 0 ≤ X) (h1 : 0 ≤ a) (h2 : 0 ≤ b)
    (h : (1-r)*X ≤ 2*a+32*b) :
    X ≤ 64*(a+b) := by
  nlinarith only [h, h1, h2, mul_le_mul_of_nonneg_right hr hX]

#print axioms shift
#print axioms room
#print axioms inner_group
#print axioms positive_tail
#print axioms negative_tail
#print axioms pair_cone
#print axioms reverse_energy
#print axioms reverse_weight
#print axioms absorb
end ThermalSamples
