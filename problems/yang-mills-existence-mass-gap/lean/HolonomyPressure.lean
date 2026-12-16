import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite algebra for Wilson pressure and the compact holonomy potential.
The geometric covering, analytic comparison and limiting arguments are
proved in the accompanying article. None of these is postulated here.
-/

namespace HolonomyPressure

/-- Discriminant estimate for a nonnegative scalar trace excess along a curve. -/
theorem excessDerivative (E d C : ℝ) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 ≤ E + d*t + C*t^2) :
    d^2 ≤ 4*C*E := by
  have ht := h (-d/(2*C))
  have heq : 4*C*(E + d*(-d/(2*C)) + C*(-d/(2*C))^2) = 4*C*E - d^2 := by
    field_simp
    ring
  have hp : 0 ≤ 4*C := by linarith
  linarith [mul_nonneg hp ht]

/-- The multiplier of a length-n lazy return, before division by n. -/
def weight (z : ℝ) (n : ℕ) := z^n*(1+(n:ℝ)*(1-z))

theorem weightStep (z : ℝ) (n : ℕ) :
    weight z n - weight z (n+1) = z^n*((n:ℝ)+1)*(1-z)^2 := by
  unfold weight
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem weightRange (z : ℝ) (hz : 0 ≤ z) (hZ : z ≤ 1) (n : ℕ) :
    0 ≤ weight z n ∧ weight z n ≤ 1 := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  constructor
  · unfold weight
    exact mul_nonneg (pow_nonneg hz n)
      (add_nonneg zero_le_one (mul_nonneg hn (sub_nonneg.mpr hZ)))
  · induction n with
    | zero => simp [weight]
    | succ n ih =>
        have hstep := weightStep z n
        have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
        have hpos := mul_nonneg (mul_nonneg (pow_nonneg hz n)
          (add_nonneg hn' zero_le_one)) (sq_nonneg (1-z))
        have hprev := ih hn'
        linarith

/-- Quadratic loss for every length, including zero. -/
theorem weightDeficit (z : ℝ) (hz : 0 ≤ z) (hZ : z ≤ 1) (n : ℕ) :
    1 - weight z n ≤ ((n:ℝ)*((n:ℝ)+1)/2)*(1-z)^2 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
      have ht : z^n ≤ 1 := pow_le_one₀ hz hZ
      have hp : 0 ≤ (n:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht hp) (sq_nonneg (1-z))
      rw [Nat.cast_add, Nat.cast_one]
      linarith [weightStep z n]

/-- One dyadic merge only interchanges runs in distinct directions. -/
theorem mergeBound (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem transportDefect (x y e : ℝ) (he : 0 < e) :
    (1-e)*x^2-y^2/e ≤ (x+y)^2 := by
  have heq : e*((x+y)^2-((1-e)*x^2-y^2/e)) =
      (e*x+y)^2+e*y^2 := by
    field_simp
    ring
  by_contra! hn
  have hm := mul_neg_of_pos_of_neg he (sub_neg.mpr hn)
  linarith [sq_nonneg (e*x+y), mul_nonneg he.le (sq_nonneg y)]

/-- Dual formulation of the current absorption step. -/
theorem absorbCurrent (x y e : ℝ) (he : 0 < e) :
    2*x*y ≤ e*x^2 + y^2/e := by
  have heq : e*(e*x^2 + y^2/e - 2*x*y) = (e*x-y)^2 := by
    field_simp
    ring
  by_contra! hn
  have hm := mul_neg_of_pos_of_neg he (sub_neg.mpr hn)
  linarith [sq_nonneg (e*x-y)]

/-- The linearized gauge score with a skew two-plane generator. -/
theorem gaugeSkew (p q r s a : ℝ) :
    (p-r)*(a*(q+s)/2)+(q-s)*(-a*(p+r)/2)=a*(p*s-q*r) := by
  ring

/-- One ordered cubic monomial, with three possibly distinct entries. -/
theorem cubicPolarization (a b c d e f : ℝ) :
    a*b*c-d*e*f =
      ((b*c+e*f)*(a-d)+(a*c+d*f)*(b-e)+(a*b+d*e)*(c-f))/2
      -(a-d)*(b-e)*(c-f)/2 := by
  ring

/-- Telescoping a cubic at a Gaussian argument. -/
theorem cubicExpansion (a b c x y z : ℝ) :
    (a+x)*(b+y)*(c+z) =
      a*b*c+(b*c*x+a*c*y+a*b*z)+(a*y*z+b*x*z+c*x*y)+x*y*z := by
  ring

/-- Cauchy on the off-diagonal inverse entries of a local stencil. -/
theorem stencilEntry (a b x y : ℝ) :
    4*(a*b)*(x*y) ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*x-b*y), sq_nonneg (a*y-b*x)]

/-- Both index sums in the weighted trace are retained. -/
theorem localTrace {ι : Type*} (s : Finset ι) (A : ι → ℝ)
    (X Y : ι → ι → ℝ) (K : ℝ)
    (hr : ∀ i ∈ s, ∑ j ∈ s, (X i j ^2 + Y i j ^2) ≤ 2*K)
    (hc : ∀ j ∈ s, ∑ i ∈ s, (X i j ^2 + Y i j ^2) ≤ 2*K) :
    ∑ i ∈ s, ∑ j ∈ s, A i*A j*(X i j*Y i j) ≤ K*(∑ i ∈ s, A i ^2) := by
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, A i ^2*(X i j ^2+Y i j ^2))
      ≤ 2*K*(∑ i ∈ s, A i ^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum, mul_comm (2*K)]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, A j ^2*(X i j ^2+Y i j ^2))
      ≤ 2*K*(∑ i ∈ s, A i ^2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.mul_sum, mul_comm (2*K)]
    exact mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg _)
  have h₃ : 4*(∑ i ∈ s, ∑ j ∈ s, A i*A j*(X i j*Y i j)) ≤
      (∑ i ∈ s, ∑ j ∈ s, A i ^2*(X i j ^2+Y i j ^2))+
      (∑ i ∈ s, ∑ j ∈ s, A j ^2*(X i j ^2+Y i j ^2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    linarith [stencilEntry (A i) (A j) (X i j) (Y i j)]
  linarith

theorem entropyGain (H K X tail : ℝ) (hs : 0 ≤ H) (hK : 0 ≤ K)
    (hx : X^2 ≤ H*K) (htail : tail ≤ H/4) :
    X + tail - H ≤ K := by
  nlinarith [sq_nonneg (X - H/2), sq_nonneg (X - K), sq_nonneg (H - K)]

theorem tiltFraction (e : ℝ) (he : 0 ≤ e) :
    (1-e)*(1+e/10) ≤ (1-e/2)*(1-e/10) := by
  nlinarith

theorem traceReserve (e D : ℝ) :
    (1-e/2)*D + e*D/16 + (e*D/8)/2-D = -3*e*D/8 := by
  ring

theorem gaussianDimension (b V p : ℝ) :
    4*b*V - b*(V-p)=3*b*V+b*p := by
  ring

/-- Bulk and thin aspect ratios from the integer scaling relations. -/
theorem pressurePowers (R h L b : ℝ) (hR : 0 < R) (hh : 0 < h)
    (hL : 0 < L) (hscale : h^5*L^5=b*R) :
    (L/(h^3*R))^5 = L^20/(b^3*R^8) := by
  have hb' : b=h^5*L^5/R := by
    field_simp
    linarith
  rw [hb']
  field_simp
  ring

theorem thermalPower (R L b : ℝ) (hb : 0 < b) (hR : 0 < R) :
    (R^4)^5 * (L^20/(b^3*R^8)) = R^12*L^20/b^3 := by
  field_simp
  ring

end HolonomyPressure

#print axioms HolonomyPressure.excessDerivative
#print axioms HolonomyPressure.weightStep
#print axioms HolonomyPressure.weightRange
#print axioms HolonomyPressure.weightDeficit
#print axioms HolonomyPressure.mergeBound
#print axioms HolonomyPressure.transportDefect
#print axioms HolonomyPressure.absorbCurrent
#print axioms HolonomyPressure.gaugeSkew
#print axioms HolonomyPressure.cubicPolarization
#print axioms HolonomyPressure.cubicExpansion
#print axioms HolonomyPressure.stencilEntry
#print axioms HolonomyPressure.localTrace
#print axioms HolonomyPressure.entropyGain
#print axioms HolonomyPressure.tiltFraction
#print axioms HolonomyPressure.traceReserve
#print axioms HolonomyPressure.gaussianDimension
#print axioms HolonomyPressure.pressurePowers
#print axioms HolonomyPressure.thermalPower
