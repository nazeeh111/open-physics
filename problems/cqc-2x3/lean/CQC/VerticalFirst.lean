import CQC.VerticalRecurrence
import CQC.VerticalTail

/-! First divided differences of W. The two recurrences correspond
to varying the first argument and the second argument, respectively. -/
noncomputable section
namespace CQC.Cover.Vertical
open Finset

def powerFirst (t v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => v*powerFirst t v n+t^n

def firstX (s t w : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (w+t)*firstX s t w n + base t s n

def firstY (s t v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (s+v)*firstY s t v n + base t s n + powerFirst t v (n+1)

def deltaX (s t w : ℝ) (n : ℕ) := firstX s t w n/(2*(n:ℝ)+3)

def deltaY (s t v : ℝ) (n : ℕ) :=
  (firstY s t v n-c*((n:ℝ)+1)*powerFirst t v n)/(2*(n:ℝ)+3)

theorem first_power (t v : ℝ) (n : ℕ) : v^n-t^n = (v-t)*powerFirst t v n := by
  induction n with
  | zero => simp [powerFirst]
  | succ n ih =>
    rw [pow_succ,pow_succ,powerFirst]
    linarith only [congrArg (fun a : ℝ => v*a) ih]

theorem first_x (s t w : ℝ) (n : ℕ) :
    base t w n-base t s n = (w-s)*firstX s t w n := by
  induction n with
  | zero => simp [base_zero,firstX]
  | succ n ih =>
    rw [base_next,base_next,firstX]
    linarith only [congrArg (fun a : ℝ => (w+t)*a) ih]

theorem first_y (s t v : ℝ) (n : ℕ) :
    base v s n-base t s n = (v-t)*firstY s t v n := by
  induction n with
  | zero => simp [base_zero,firstY]
  | succ n ih =>
    rw [base_next,base_next,firstY]
    linarith only [congrArg (fun a : ℝ => (s+v)*a) ih,first_power t v (n+1)]

theorem delta_x (s t w : ℝ) (n : ℕ) :
    partialSum (wPolynomial w t) n - partialSum (wPolynomial s t) n =
      (w-s)*partialSum (deltaX s t w) n := by
  rw [partialSum,partialSum,← sum_sub_distrib,partialSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← w_eval,← w_eval,w_base,w_base,deltaX,← sub_div,← mul_div_assoc]
  congr 1
  linarith only [first_x s t w i]

theorem delta_y (s t v : ℝ) (n : ℕ) :
    partialSum (wPolynomial s v) n - partialSum (wPolynomial s t) n =
      (v-t)*partialSum (deltaY s t v) n := by
  rw [partialSum,partialSum,← sum_sub_distrib,partialSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← w_eval,← w_eval,w_base,w_base,deltaY,← sub_div,← mul_div_assoc]
  congr 1
  linarith only [first_y s t v i,
    congrArg (fun u : ℝ => c*((i:ℝ)+1)*u) (first_power t v i)]

end CQC.Cover.Vertical
