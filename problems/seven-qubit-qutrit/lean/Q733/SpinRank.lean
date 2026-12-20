import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Scalar steps in the spin rank test. The Hilbert--Schmidt estimates
and three-copy certificate are inputs. Squared Euclidean lengths apply
to a list of all real and imaginary matrix coordinates. -/
namespace Q733.SpinRank
open Finset
set_option maxHeartbeats 600000

theorem single_shadow (s a : ℝ) (hs : 0 ≤ s) (cap : s ≤ 1/4) :
    (1+a)*6*s ≤ 12*a^2 + (6+3/16)*s := by
  linarith only [sq_nonneg (4*a-s), mul_nonneg hs (sub_nonneg.mpr cap)]

theorem profile (c x : ℝ) (hx : 0 ≤ x) (cap : c ≤ 1.411) (rad : x^2 = 20*c/21) :
    1+x ≤ 19/10*(1+c/9) ∧
    3/2*(1-c/2)*(1+x-43/32*(1+c/9)) ≤ 5/8*c*(1+c/9) := by
  have ceil : x ≤ 6/5 := by
    linarith only [cap,rad,sq_nonneg (x-6/5)]
  have eq : c = 21/20*x^2 := by linarith only [rad]
  rw [eq]
  constructor
  · linarith only [ceil, sq_nonneg (x-6/5)]
  · have f := sq_nonneg (x-293/500)
    linarith only [hx,f,mul_nonneg hx f, mul_nonneg (mul_nonneg hx
      (sub_nonneg.mpr ceil)) f]

theorem reserve (u w v : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hv : 14*v^2=w^2) (h : u^2+w^2=1) :
    9.1652 * w*(1+w)*((5/4)^2/24 + (19/5)^2/(36*(9/4))*(v+u)^2) ≤ 2*(5/4) := by
  have part : (v+u)^2 ≤ w^2/4+7/5*(1-w^2) := by
    linarith only [hv,h,sq_nonneg (5*v-2*u)]
  have f := sq_nonneg (w-4/5)
  have g := mul_le_mul_of_nonneg_left part (mul_nonneg hw (by linarith only [hw] : 0 ≤ 1+w))
  linarith only [g,hw',f,mul_nonneg hw f,mul_nonneg (sq_nonneg w) f]

theorem spin_term (u z h N : ℝ) (rad : z^2=h*N/6) (hn : 0 < N) :
    2*(5/4)*u*z ≤ (5/4)^2*N*u^2/24+4*h := by
  apply le_of_mul_le_mul_right _ hn
  linarith only [rad,sq_nonneg (5/4*N*u-24*z)]

theorem certificate (N G c h s e U base spread loss cross site : ℝ)
    (gram : base ≤ 42/(19/5)+19/5+9/4*c+
       (3/(19/5)+(19/5)/14)^2/(4*(9/4))*(14/3)+spread)
    (control : cross+spread ≤ loss+4*h)
    (cost : site ≤ 2*(5/4)*9.1652/36*(2/3*U+9/64*h))
    (norm : 0 ≤ base + ((5/4)^2*G-2*(5/4)*N+6*(2*(5/4)+(5/4)^2)*s+
       (5/4)^2*e)/(19/5) - 2*(5/4)*N/9.1652 - loss + cross + site)
    (test : 42/(19/5)+19/5+9/4*c+(3/(19/5)+(19/5)/14)^2/(4*(9/4))*(14/3)+
       4*h-2*(5/4)*N/9.1652+
       ((5/4)^2*G-2*(5/4)*N+6*(2*(5/4)+(5/4)^2)*s+(5/4)^2*e)/(19/5)+
       2*(5/4)*9.1652/36*(2/3*U+9/64*h) < 0) : False := by
  linarith only [gram,control,cost,norm,test]


variable {ι : Type*}

theorem difference (S : Finset ι) (x y : ι → ℝ) (b : ℝ) :
    (1-b)*(b*∑ i ∈ S, x i ^ 2) - (1-b)*(∑ i ∈ S, y i ^ 2) ≤
      b * ∑ i ∈ S, (x i - y i)^2 := by
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [sq_nonneg (b*x i - y i)]

theorem pure_fifteen (S : Finset ι) (x y : ι → ℝ) (c a u : ℝ)
    (low : 648/15 ≤ a) (shift : 1296/44 ≤ u)
    (left : a-u ≤ ∑ i ∈ S, x i ^ 2)
    (right : ∑ i ∈ S, y i ^ 2 ≤ 36-u)
    (diff : ∑ i ∈ S, (x i-y i)^2 ≤ 3/2*(1-3*c)) (small : 0.049839 < c) :
    False := by
  linarith only [difference S x y (7/10),low,shift,left,right,diff,small]

theorem pure_sixteen (S : Finset ι) (x y : ι → ℝ) (c a u : ℝ)
    (low : 648/16 ≤ a) (shift : 1296/48 ≤ u)
    (left : a-u ≤ ∑ i ∈ S, x i ^ 2)
    (right : ∑ i ∈ S, y i ^ 2 ≤ 36-u)
    (diff : ∑ i ∈ S, (x i-y i)^2 ≤ 3/2*(1-3*c)) :
    c ≤ 7/30 := by
  linarith only [difference S x y (4/5),low,shift,left,right,diff]

theorem pure_seventeen (S : Finset ι) (x y : ι → ℝ) (c a u : ℝ)
    (low : 648/17 ≤ a) (shift : 1296/50 ≤ u)
    (left : a-u ≤ ∑ i ∈ S, x i ^ 2)
    (right : ∑ i ∈ S, y i ^ 2 ≤ 36-u)
    (diff : ∑ i ∈ S, (x i-y i)^2 ≤ 3/2*(1-3*c)) :
    c ≤ 14/45 := by
  linarith only [difference S x y (10/11),low,shift,left,right,diff]

end Q733.SpinRank
