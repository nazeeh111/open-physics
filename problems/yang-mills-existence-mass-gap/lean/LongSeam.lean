import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite steps from Long transports on open Wilson slabs. The article
proves the path and operator estimates and supplies the consistency
conditions for these scalar identities.
-/

namespace LongSeam

/-- The planar fan costs a bounded amount in squared edge current
on any one dyadic arm interval. -/
theorem stage (m : ℕ → ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1/u)
    (h : ∑ i ∈ Finset.range n, m i ≤ 3*u) :
    ∑ i ∈ Finset.range n, (m i)^2 ≤ 3 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/u)*m i := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hm i).2 (hm i).1
    _ = 1/u * ∑ i ∈ Finset.range n, m i := by
      clear h
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, mul_add]
    _ ≤ 1/u * (3*u) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 := by field_simp

/-- The opposite offset v' may be twice the current width. -/
theorem exchange (a v v' L : ℝ) (ha : 0 ≤ a) (hv : 0 < v)
    (hL : 0 ≤ L) (h : v' ≤ 2*v) (h' : v ≤ a) :
    v'*(1+L+a/v) ≤ 2*a*(2+L) := by
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+L+a/v)
  have h2 : 2*v*(1+L+a/v)=2*v*(1+L)+2*a := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 1+L)
  linarith only [h1,h2,h3]

/-- Cumulative displacements still leave spacing for a recursive call. -/
theorem spacing (s p x y u v : ℝ) (h : 8*p*s ≤ y-x)
    (hx : u ≤ x+p*s) (hy : y-p*s ≤ v) : 6*p*s ≤ v-u := by
  linarith

/-- A small recursive coefficient can be absorbed independently of scale. -/
theorem absorb (a b C K : ℝ) (ha : a ≤ C) (hb : b ≤ K/2)
    (h : 2*C ≤ K) : a+b ≤ K := by linarith

/-- Exact density conversion for the auxiliary cube. -/
theorem count (W H k R : ℝ) (h : 0 < H) :
    W * (k*R*H^3) / H = k*H^2*R*W := by
  field_simp
  ring

/-- The effective count in the exponent. -/
theorem rate (N s B L W H : ℝ) (hs : 0 < s)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H) :
    (B*W/(H*s^4*L^3)) * (N*s*L^3/B) = W*N/H/s^3 := by
  field_simp
  ring

/-- Below the length of the segment, equal endpoint signs preserve it. -/
theorem parent (x a l : ℤ) : (x+l+a)-(x+a)=l := by ring

/-- One-half propagation of an adjacent-parent discrepancy. -/
theorem coarse (D c M u t : ℝ) (h : D ≤ c*(2*u)/t+M) :
    D/2 ≤ c*u/t + M/2 := by
  have h1 : c*(2*u)/t=2*(c*u/t) := by ring
  linarith only [h,h1]

/-- The terminal size pays for long segments. -/
theorem terminal (q W l B : ℝ) (hq : 0 < q)
    (hB : 0 < B) (hl : 0 ≤ l) (h : l ≤ W)
    (hw : B*W ≤ 4*q^2) :
    (l/q)^2 ≤ 4*l/B := by
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity : 0 < q^2) hB).mpr
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B)
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hw) hl
  linarith only [h2]

/-- Adding the two errors on the gauged horizontal segments. -/
theorem mixed (x u v w : ℝ) (hx : 0 ≤ x) (h : x ≤ u+v+w) :
    x^2 ≤ 3*(u^2+v^2+w^2) := by
  have h1 := mul_self_le_mul_self hx h
  linarith only [h1,sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (u-w)]

/-- The fraction argument for a simultaneous middle slice. -/
theorem frequency (k W B t : ℝ) (hb : 0 < B) (hw : 0 < k*W)
    (h : t ≤ k*W*B) : t < (k*W/6)*(7*B) := by
  linarith only [h,mul_pos hw hb]

#print axioms stage
#print axioms exchange
#print axioms spacing
#print axioms absorb
#print axioms count
#print axioms rate
#print axioms parent
#print axioms coarse
#print axioms terminal
#print axioms mixed
#print axioms frequency
end LongSeam
