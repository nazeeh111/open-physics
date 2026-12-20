import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exact-weight logical tomography. All variables here are real.
The final theorem takes the nine ordinary and spin transform rows,
a simplex inequality and the indicated bounds as explicit hypotheses.
It does not postulate existence of a code or a moment functional. -/

namespace Q733.Tomography
noncomputable section

theorem eigenvalue_bounds (a b c : ℝ)
    (s : a+b+c = 0) (m : a^2+b^2+c^2 = 1) :
    a^2 ≤ 2/3 ∧ -(1/2) ≤ b*c ∧ b*c ≤ 1/6 ∧ 2*b*c = 2*a^2-1 := by
  have e : (b+c)^2 = a^2 := by
    rw [show b+c = -a by linarith, neg_sq]
  have q := sq_nonneg (b-c)
  have r := sq_nonneg a
  constructor
  · nlinarith
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- Express a quadratic term for an alternating overlap matrix
in terms of the three line versus plane differences. -/
theorem alternating_sum (a b c A B C : ℝ)
    (s : a+b+c = 0) (m : a^2+b^2+c^2 = 1) :
    2*(b*c*A + c*a*B + a*b*C) =
      a^2*(A-B-C) + b^2*(B-A-C) + c^2*(C-A-B) := by
  have u : 2*b*c = 2*a^2-1 := (eigenvalue_bounds a b c s m).2.2.2
  have v : 2*c*a = 2*b^2-1 :=
    (eigenvalue_bounds b c a (by linarith) (by linarith)).2.2.2
  have w : 2*a*b = 2*c^2-1 :=
    (eigenvalue_bounds c a b (by linarith) (by linarith)).2.2.2
  linear_combination A*u + B*v + C*w + (A+B+C)*m

theorem weighted (a b c A B C r : ℝ)
    (m : a^2+b^2+c^2 = 1) (u : r ≤ A) (v : r ≤ B) (w : r ≤ C) :
    r ≤ a^2*A+b^2*B+c^2*C := by
  have g := mul_le_mul_of_nonneg_left u (sq_nonneg a)
  have h := mul_le_mul_of_nonneg_left v (sq_nonneg b)
  have k := mul_le_mul_of_nonneg_left w (sq_nonneg c)
  linarith only [g,h,k,congrArg (fun x : ℝ => x*r) m]

set_option maxHeartbeats 8000000 in
theorem nine_bounds (f h b g p t v x y z l : ℝ)
    (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ)
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (mass : 5*(f+h)+b+g+4*(p+t+v) ≤ 1)
    (xl : -3*p ≤ 2*x) (xh : 2*x ≤ p)
    (yl : -3*t ≤ 2*y) (yh : y ≤ 2*t)
    (zl : -3*v ≤ 2*z) (zh : z ≤ 2*v)
    (ll : 22/100 ≤ 3+f+b-2*t+l)
    (lh : 51/100 ≤ 2-f+2*h-g-2*t-3*p-3*v-l)
    (t0 : 128 = u03 + u04 + u05 + u06 + u12 + u13 + u14 + u15 + u16)
    (t1 : 128*f = 6*u03 + 2*u04 - 2*u05 - 6*u06 + 10*u12 + 6*u13 + 2*u14 - 2*u15 - 6*u16)
    (t2 : 128*h = 3*u03 + 3*u04 + 3*u05 + 3*u06 - u12 - u13 - u14 - u15 - u16)
    (t3 : 128*b = 3*u03 - 9*u04 - 5*u05 + 15*u06 + 31*u12 + 3*u13 - 9*u14 - 5*u15 + 15*u16)
    (t4 : 128*g = 18*u03 + 6*u04 - 6*u05 - 18*u06 - 10*u12 - 6*u13 - 2*u14 + 2*u15 + 6*u16)
    (t5 : 128*x = -u03 + u04 - u05 + u06 - u12 + u13 - u14 + u15 - u16)
    (t6 : 128*y = -6*u03 + 2*u04 + 2*u05 - 6*u06 - 10*u12 + 6*u13 - 2*u14 - 2*u15 + 6*u16)
    (t7 : 128*z = -3*u03 + 3*u04 - 3*u05 + 3*u06 + u12 - u13 + u14 - u15 + u16)
    (t8 : 128*l = -18*u03 + 6*u04 + 6*u05 - 18*u06 + 10*u12 - 6*u13 + 2*u14 + 2*u15 - 6*u16) :
    52/100 ≤ u03 ∧ 194/100 ≤ u04 ∧ 44/100 ≤ u05 ∧
    102/100 ≤ u06 ∧ 44/100 ≤ u12 ∧ 602/100 ≤ u13 ∧
    1702/100 ≤ u14 ∧ 1694/100 ≤ u15 ∧ 1650/100 ≤ u16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : 128*(4 + 2*f + 4*h + 2*g - 4*x - 2*y - 4*z - 2*l - u03) = 0 := by
      linear_combination 4*t0 + 2*t1 + 4*t2 + 2*t4 - 4*t5 - 2*t6 - 4*t7 - 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xh, yh, zh, lh]
  · have e : 128*(12 + 2*f + 12*h + 2*g + 12*x + 2*y + 12*z + 2*l - u04) = 0 := by
      linear_combination 12*t0 + 2*t1 + 12*t2 + 2*t4 + 12*t5 + 2*t6 + 12*t7 + 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xl, yl, zl, ll]
  · have e : 128*(12 - 2*f + 12*h - 2*g - 12*x + 2*y - 12*z + 2*l - u05) = 0 := by
      linear_combination 12*t0 - 2*t1 + 12*t2 - 2*t4 - 12*t5 + 2*t6 - 12*t7 + 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xh, yl, zh, ll]
  · have e : 128*(4 - 2*f + 4*h - 2*g + 4*x - 2*y + 4*z - 2*l - u06) = 0 := by
      linear_combination 4*t0 - 2*t1 + 4*t2 - 2*t4 + 4*t5 - 2*t6 + 4*t7 - 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xl, yh, zl, lh]
  · have e : 128*(6 + 2*f + 2*b - 2*y + 2*l - u12) = 0 := by
      linear_combination 6*t0 + 2*t1 + 2*t3 - 2*t6 + 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, yh, ll]
  · have e : 128*(12 + 6*f - 4*h - 2*g + 12*x + 6*y - 4*z - 2*l - u13) = 0 := by
      linear_combination 12*t0 + 6*t1 - 4*t2 - 2*t4 + 12*t5 + 6*t6 - 4*t7 - 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xl, yl, zh, lh]
  · have e : 128*(24 + 2*f - 12*h - 4*b - 2*g - 36*x - 2*y + 12*z - 2*l - u14) = 0 := by
      linear_combination 24*t0 + 2*t1 - 12*t2 - 4*t3 - 2*t4 - 36*t5 - 2*t6 + 12*t7 - 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xh, yh, zl, lh]
  · have e : 128*(36 - 6*f - 12*h + 2*g + 36*x - 6*y - 12*z + 2*l - u15) = 0 := by
      linear_combination 36*t0 - 6*t1 - 12*t2 + 2*t4 + 36*t5 - 6*t6 - 12*t7 + 2*t8
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xl, yh, zh, ll]
  · have e : 128*(18 - 4*f - 4*h + 2*b + 2*g - 12*x + 4*y + 4*z - u16) = 0 := by
      linear_combination 18*t0 - 4*t1 - 4*t2 + 2*t3 + 2*t4 - 12*t5 + 4*t6 + 4*t7
    linarith only [e, mass, hf, hh, hb, hg, hp, ht, hv, xh, yl, zl]

end
end Q733.Tomography
