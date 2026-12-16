import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite comparisons used in the lattice and continuum flat gauge paper.
The group construction, Banach implicit function argument and limiting
estimates are analytic proofs in the accompanying manuscript.
-/

namespace FlatComparison

/-- A two-index coefficient in the complex normal-space wedge identity. -/
theorem wedgePair (a b c d x y u v : ℝ) :
    ((a*u-b*v)-(c*x-d*y))^2 + ((a*v+b*u)-(c*y+d*x))^2 +
      2*((a*x+b*y)*(c*u+d*v)+(a*y-b*x)*(c*v-d*u)) =
    (a^2+b^2)*(u^2+v^2)+(c^2+d^2)*(x^2+y^2) := by
  ring

/-- Parallel components bracketed with a normal variation cancel by invariance. -/
theorem skewOrthogonal (a b c x y z : ℝ) :
    a*(b*z-c*y)+b*(c*x-a*z)+c*(a*y-b*x)=0 := by
  ring

/-- The dyadic panel power is positive at the fractional integration index. -/
theorem panelExponent (d : ℝ) (hd : 0 < d) :
    2-d+(d-1)*((d-1)/d)=1/d := by
  field_simp
  ring

/-- Both height estimates use the same truncation f=λ². -/
theorem interpolationPower (d p q : ℝ) (hp : 0<p) (h : q*(d-p)=d*p) :
    d-q+(2*p-d)*(q/p-1)=d-2*p := by
  field_simp
  linarith

theorem endpointPower (d p : ℝ) (hp : 0 < p) :
    1-d/p+d/(2*p)=1-d/(2*p) := by
  field_simp
  ring

def barrier (t : ℝ) : ℝ := t+8*t^2

theorem barrierIdentity (t : ℝ) :
    barrier t/2 - barrier (t/2+t^2) = t^2*(1-8*t-8*t^2) := by
  unfold barrier
  ring

theorem barrierStep (t u e : ℝ) (ht : 0 ≤ t) (hT : t ≤ 1/10)
    (hu : 0 ≤ u) (hU : u ≤ 1/10) (he : 0 ≤ e)
    (h : u ≤ t/2+t^2+e) :
    barrier u ≤ barrier t/2 + 3*e := by
  let z := t/2+t^2
  have hz : 0 ≤ z := by dsimp [z]; nlinarith
  have hZ : z ≤ 1/10 := by dsimp [z]; nlinarith
  have hfac : 0 ≤ 1-8*t-8*t^2 := by nlinarith
  have hb : barrier z ≤ barrier t/2 := by
    dsimp [z]
    linarith [barrierIdentity t, mul_nonneg (sq_nonneg t) hfac]
  have hmin : 0 ≤ 1+8*(u+z) := by linarith
  have hmax : 1+8*(u+z) ≤ 3 := by
    dsimp [z]
    nlinarith
  have hd : barrier u - barrier z = (u-z)*(1+8*(u+z)) := by
    unfold barrier
    ring
  have huz : u-z ≤ e := by dsimp [z]; linarith
  have hprod := mul_le_mul_of_nonneg_right huz hmin
  have hprod' := mul_le_mul_of_nonneg_left hmax he
  linarith

/-- Refining arbitrarily many times preserves the geometric multiplier 1/2. -/
theorem barrierIteration (n : ℕ) (t e : ℕ → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : ∀ i, t i ≤ 1/10)
    (he : ∀ i, 0 ≤ e i) (h : ∀ i, t i ≤ t (i+1)/2+(t (i+1))^2+e i) :
    barrier (t 0) ≤ (1/2:ℝ)^n*barrier (t n)+
      ∑ i ∈ Finset.range n, (1/2:ℝ)^i*(3*e i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : 0 ≤ (1/2:ℝ)^k := pow_nonneg (by norm_num) _
    have hstep := barrierStep _ _ _ (ht (k+1)) (hT (k+1)) (ht k) (hT k) (he k) (h k)
    linarith [mul_le_mul_of_nonneg_left hstep hpow]

theorem barrierScale (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ 1/10) :
    x ≤ barrier x ∧ barrier x ≤ 2*x := by
  unfold barrier
  constructor <;> nlinarith

theorem highCoercive (linear loss C small : ℝ)
    (hl : 0 ≤ linear) (hb : loss ≤ C*small*linear)
    (hs : C*small ≤ 1/2) : linear-loss ≥ linear/2 := by
  linarith [mul_le_mul_of_nonneg_right hs hl]

theorem quadraticAbsorb (norm C err : ℝ)
    (hn : 0 ≤ norm) (hc : C*norm ≤ 1/2)
    (h : norm ≤ C*norm^2+err) : norm ≤ 2*err := by
  nlinarith [mul_le_mul_of_nonneg_right hc hn]

theorem continuationSlope (t b v : ℝ)
    (h : v ≤ 2*t*b^2) :
    2*v-8*t*b^2 ≤ -4*t*b^2 := by
  linarith

theorem interpolationDerivative (d p : ℝ) (hd : 0<d) (hp : 0<p) :
    1/(2*p*d/(2*p+d))=1/d+1/(2*p) := by
  rw [one_div, inv_div]
  field_simp
  ring_nf
  simp

/-- The error that survives the harmonic test is quadratic in the complement. -/
theorem harmonicTest (f d b w : ℝ) (h : f*d=0) (k : f*b=0) :
    (f+d+b+w)*(d+b+2*w)=2*f*w+(d+b+w)*(d+b+2*w) := by
  linarith

theorem gradientReserve (g d : ℝ) (hd : 0 < d) (h : d^2/2 ≤ g*d) :
    d ≤ 2*g := by
  nlinarith

theorem sharpPowers (t : ℝ) : (t^3)^4=(t^4)^3 ∧ (t^2)^2=t^4 := by
  constructor <;> ring

end FlatComparison

#print axioms FlatComparison.wedgePair
#print axioms FlatComparison.skewOrthogonal
#print axioms FlatComparison.panelExponent
#print axioms FlatComparison.interpolationPower
#print axioms FlatComparison.endpointPower
#print axioms FlatComparison.barrierIdentity
#print axioms FlatComparison.barrierStep
#print axioms FlatComparison.barrierIteration
#print axioms FlatComparison.barrierScale
#print axioms FlatComparison.highCoercive
#print axioms FlatComparison.quadraticAbsorb
#print axioms FlatComparison.continuationSlope
#print axioms FlatComparison.interpolationDerivative
#print axioms FlatComparison.harmonicTest
#print axioms FlatComparison.gradientReserve
#print axioms FlatComparison.sharpPowers
