import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A semantic certificate calculus. Rows denote real functions of a
candidate state. The rule for products uses a positive two by two
compression of its covariance. The code generating the specific rows
and the finite case analysis are outside this file. -/
namespace Q733.NullityProof
noncomputable section
set_option maxHeartbeats 1200000
open Finset

def PositivePair (a b c : ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ a*s^2 + 2*b*s*t + c*t^2

theorem cross_zero {a b c : ℝ}
    (h : PositivePair a b c) (u : a=0) : b=0 := by
  have v : 0 ≤ c := by simpa using h 0 1
  have p := h (-(1+c)) b
  rw [u] at p
  have w : (2+c)*b^2 ≤ 0 := by linarith
  by_contra k
  exact (not_lt_of_ge w) (mul_pos (by linarith) (sq_pos_of_ne_zero k))

variable {X : Type*}

/-- Null tests are closed under combining rows, removing a nonzero
factor, and setting an entire covariance row to zero. -/
inductive Proved (domain : X → Prop) (base : (X → ℝ) → Prop) : (X → ℝ) → Prop
  | given (u) (h : base u) : Proved domain base u
  | combine (u v) (a b : ℝ) (h : Proved domain base u) (k : Proved domain base v) :
      Proved domain base (fun x => a * u x - b * v x)
  | cancel (u w : X → ℝ) (nz : ∀ x, domain x → w x ≠ 0)
      (h : Proved domain base (fun x => w x * u x)) : Proved domain base u
  | polarize (u v w : X → ℝ) (ps : ∀ x, domain x → PositivePair (u x) (v x) (w x))
      (h : Proved domain base u) : Proved domain base v

variable {domain : X → Prop} {base : (X → ℝ) → Prop}

theorem sound {u : X → ℝ} (proof : Proved domain base u)
    (x : X) (hx : domain x) (initial : ∀ v, base v → v x = 0) : u x=0 := by
  induction proof with
  | given v h => exact initial v h
  | combine u v a b h k ih ik => simp [ih,ik]
  | cancel v w nz h ih => exact (mul_eq_zero.mp ih).resolve_left (nz x hx)
  | polarize v t w ps h ih => exact cross_zero (ps x hx) ih

theorem excludes {u : X → ℝ} (proof : Proved domain base u)
    (positive : ∀ x, domain x → 0 < u x)
    (initial : ∀ x, domain x → ∀ v, base v → v x=0) :
    ∀ x, ¬ domain x := by
  intro x hx
  exact (positive x hx).ne' (sound proof x hx (initial x hx))

theorem vanishing_sum {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (hn : ∀ i, 0 ≤ z i) (ht : ∑ i, z i = 0) : ∀ i, z i = 0 := by
  intro i
  have q := single_le_sum (f := z) (s := univ) (fun j _ => hn j) (mem_univ i)
  exact le_antisymm (ht ▸ q) (hn i)

theorem strict_average {ι : Type*} [Fintype ι] (p r : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, r i ≤ 1)
    (s : ∑ i, p i = 1) (t : ∑ i, p i * r i = 1) :
    ∀ i, r i < 1 → p i = 0 := by
  have h : ∑ i, (p i - p i * r i) = 0 := by rw [sum_sub_distrib,s,t,sub_self]
  have v := vanishing_sum (fun i => p i - p i * r i)
    (fun i => sub_nonneg.mpr (mul_le_of_le_one_right (hp i) (hr i))) h
  intro i w
  have u : p i * (1-r i)=0 := by linear_combination v i
  exact (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr w.ne')

theorem nonzero_test {a b c : ℝ} (h : a*b=c) (v : a≠0) (w : c=0) : b=0 :=
  (mul_eq_zero.mp (h.trans w)).resolve_left v

end
end Q733.NullityProof
