import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Selected finite identities for Spatial translations and a Poincaré inequality
for Wilson theory. No field-theory or limiting assertion is formalized here.
-/
namespace MovingFront

section Products
variable {G : Type*} [Group G]

def square (a b c d : G) : G := a * b * c⁻¹ * d⁻¹

/-- Adjacent horizontal squares multiply in the transported order. -/
theorem horizontal (a b c d e f g : G) :
    (a * square e f g b * a⁻¹) * square a b c d =
      square (a * e) f (c * g) d := by
  unfold square
  group

/-- The upper row is transported down the left boundary. -/
theorem vertical (a b c d f g h : G) :
    square a b c d * (d * square c f g h * d⁻¹) =
      square a (b * f) g (d * h) := by
  unfold square
  group

/-- The temporal background survives the change of frame. -/
theorem timeFrame (u v h b w : G) :
    (u * h) * ((u * h)⁻¹ * w * (u * h) * b) * (v * (h * b))⁻¹ =
      w * u * v⁻¹ := by
  group

/-- The first link also carries the initial translating gauge. -/
theorem initialFrame (g b w v : G) :
    g * (g⁻¹ * w * b) * (v * b)⁻¹ = w * v⁻¹ := by
  group
end Products

/-- The clamping remainder persists in the kinetic difference. -/
theorem kineticDifference {E : Type*} [AddCommGroup E]
    (prev u next dw dwPrev curl grad err : E)
    (eqU : (next-u)-(u-prev) = curl + grad + err)
    (eqW : dw-dwPrev = grad) :
    (next-u-dw) - (u-prev-dwPrev) = curl + err := by
  calc
    _ = ((next-u)-(u-prev)) - (dw-dwPrev) := by abel
    _ = _ := by rw [eqU, eqW]; abel

/-- Resolvent commutator with its inner sign and order. -/
theorem inverseShift {R : Type*} [Ring R] (op res shift : R)
    (leftInv : res * op = 1) (rightInv : op * res = 1) :
    res * shift - shift * res = res * (shift * op - op * shift) * res := by
  rw [mul_sub, sub_mul, mul_assoc res (shift * op), mul_assoc shift op,
    rightInv, mul_one, ← mul_assoc res op shift, leftInv, one_mul]

section Energy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open scoped RealInnerProductSpace

/-- A discrete product rule with the boundary values retained. -/
theorem temporalSummation (u j : ℕ → H) (k : ℕ) :
    (∑ i ∈ Finset.range k, (⟪u (i+1) - u i, j i⟫ +
      ⟪u (i+1), j (i+1)-j i⟫)) =
    ⟪u k, j k⟫ - ⟪u 0, j 0⟫ := by
  calc
    _ = ∑ i ∈ Finset.range k, (⟪u (i+1), j (i+1)⟫ - ⟪u i, j i⟫) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [inner_sub_left, inner_sub_right]
      ring
    _ = _ := Finset.sum_range_sub (fun i => ⟪u i, j i⟫) k

/-- Exact subtraction of the true and model squared-action changes. -/
theorem nonlinearChange (p l u h : H) :
    ‖p+u+h‖^2 - ‖p‖^2 - ‖l+u‖^2 + ‖l‖^2 =
      2*⟪p-l,u⟫ + 2*⟪p+u,h⟫ + ‖h‖^2 := by
  rw [norm_add_sq_real, norm_add_sq_real p u, norm_add_sq_real l u,
    inner_sub_left]
  ring
end Energy

/-- An elementary consequence of the squared Markov contraction bound. -/
theorem sectorLoss (a r d : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 4)
    (sq : ((1-a)^2+a*d)*r^2 ≤ (1-a)^2) :
    a*d ≤ 8*(1-r) := by
  by_cases small : r ≤ 1/2
  · have ad : a*d ≤ (1/2:ℝ)*4 := mul_le_mul ha' hd' hd (by norm_num)
    linarith only [ad, small]
  · have lower : (1/4:ℝ) ≤ r^2 := by nlinarith only [hr, small]
    have upper : (1-a)^2 ≤ 1 := by nlinarith only [ha, ha']
    have rem : 0 ≤ 1-r^2 := by nlinarith only [hr, hr']
    calc
      a*d = 4 * (a*d*(1/4)) := by ring
      _ ≤ 4 * (a*d*r^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left lower (mul_nonneg ha hd)) (by norm_num)
      _ ≤ 4 * ((1-a)^2*(1-r^2)) := by linarith only [sq]
      _ ≤ 4 * (1*(1-r^2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right upper rem) (by norm_num)
      _ ≤ 8*(1-r) := by nlinarith only [sq_nonneg (1-r)]

#print axioms horizontal
#print axioms vertical
#print axioms timeFrame
#print axioms initialFrame
#print axioms kineticDifference
#print axioms inverseShift
#print axioms temporalSummation
#print axioms nonlinearChange
#print axioms sectorLoss
end MovingFront
