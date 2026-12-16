import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Real component identities in the infrared density theorem.
The operator input has been separated from the finite tensor algebra.
V, W, X denote values after taking real matrix elements on a common core.
The Lorentz metric is diagonal with square-one entries.
-/

noncomputable section
namespace StressContractions

abbrev I := Fin 4
abbrev Mat := I → I → ℝ
abbrev Tri := I → I → I → ℝ
def sg (i : I) : ℝ := if i = 0 then 1 else -1
def metric (i j : I) : ℝ := if i = j then sg i else 0

@[simp] theorem sign_pair (i : I) : sg i * sg i = 1 := by
  unfold sg
  split <;> norm_num

theorem lower_upper (x : I → ℝ) (a : I) :
    ∑ i, sg i * metric a i * x i = x a := by
  simp [metric, mul_ite, ite_mul]

theorem upper_lower (x : I → ℝ) (a : I) :
    ∑ i, sg i * metric i a * x i = x a := by
  simp [metric, mul_ite, ite_mul]

theorem diagonal (x : ℝ) :
    ∑ i, sg i * metric i i * x = 4 * x := by
  simp [metric, Finset.sum_const]

def contraction (V : Mat) := ∑ i, sg i * V i i

def lorentz2 (V : Mat) (a b i j : I) :=
  metric a i * V b j - metric b i * V a j +
  metric a j * V i b - metric b j * V i a

def lorentz3 (W : Tri) (a b i j k : I) :=
  metric a i * W b j k - metric b i * W a j k +
  metric a j * W i b k - metric b j * W i a k +
  metric a k * W i j b - metric b k * W i j a

theorem rank_two (V : Mat) (symm : ∀ i j, V i j = V j i)
    (trace : contraction V = 0) (a j : I) :
    ∑ i, sg i * lorentz2 V a i i j = -4 * V a j := by
  have ht : ∑ i, sg i * metric a j * V i i = 0 := by
    simp_rw [mul_comm (sg _) (metric a j), mul_assoc]
    rw [← Finset.mul_sum, show ∑ i, sg i * V i i = 0 from trace, mul_zero]
  simp only [lorentz2, mul_sub, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [lower_upper (fun i => V i j) a, diagonal, ht, upper_lower (fun i => V i a) j,
      symm j a]
  ring

def middleTrace (W : Tri) (k : I) := ∑ j, sg j * W j j k

theorem rank_three (W : Tri) (symm : ∀ i j k, W i j k = W i k j)
    (trace : ∀ i, contraction (W i) = 0) (a i k : I) :
    ∑ j, sg j * lorentz3 W a j i j k =
      metric a i * middleTrace W k - W a i k - 4 * W i a k := by
  have ht : ∑ j, sg j * metric a k * W i j j = 0 := by
    simp_rw [mul_comm (sg _) (metric a k), mul_assoc]
    rw [← Finset.mul_sum, show ∑ j, sg j * W i j j = 0 from trace i, mul_zero]
  have hm : ∑ j, sg j * metric a i * W j j k = metric a i * middleTrace W k := by
    simp_rw [mul_comm (sg _) (metric a i), mul_assoc]
    rw [← Finset.mul_sum, middleTrace]
  simp only [lorentz3, mul_sub, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hm, upper_lower (fun j => W a j k) i, lower_upper (fun j => W i j k) a,
      diagonal, ht, upper_lower (fun j => W i j a) k, symm i k a]
  ring


/-- The scalar coefficients after the two divergences have been evaluated.
x is the entry of F and y is that of D F. -/
theorem double_contraction (x y : ℝ) :
    4 * (y - 4*x) + 4 * (y - x) - 2 * (2*x + 4 * (2*x)) = 8 * (y - 5*x) := by
  ring

/-- Vector component used in the symmetric rank-four estimate. -/
theorem symmetrization (m a b c v : ℝ) (h : m * (a - b) = -2 * v)
    (hb : b = 0) (hc : c = 0) :
    m * ((2*a + b + c) / 4) = -v := by
  rw [hb] at h
  rw [hb, hc]
  linarith

/-- The two by two Gram inequality with the radial derivative from the skew action. -/
theorem derivative_bound (a b c s x : ℝ) (h : b = s*x) (hg : b^2 ≤ a*c) :
    s^2 * x^2 ≤ a*c := by
  rw [h, mul_pow] at hg
  exact hg

/-- The signed Wronskian identity implying log-convexity up to the flux.
v and w denote the first two derivatives of the density a at s. -/
theorem radial (a v w g s : ℝ) (h : (a+s*v)^2 ≤ 4*a*g) :
    -(a * (s*v + s^2*w) - s^2*v^2) ≤ a * (4*g - (a + 3*s*v + s^2*w)) := by
  linarith only [h]

end StressContractions

#print axioms StressContractions.rank_two
#print axioms StressContractions.rank_three
#print axioms StressContractions.double_contraction
#print axioms StressContractions.symmetrization
#print axioms StressContractions.derivative_bound
#print axioms StressContractions.radial


#print axioms StressContractions.diagonal
#print axioms StressContractions.lower_upper
#print axioms StressContractions.sign_pair
#print axioms StressContractions.upper_lower
