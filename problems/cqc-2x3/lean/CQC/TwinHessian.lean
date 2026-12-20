import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! Mixed-entropy Hessian identities and the segment constants.
The Bernstein sign checks are separate from these implications. -/

noncomputable section
namespace CQC.Twin.Hessian

def reduced (a P Q R c k L : ℝ) :=
  let D := Q-c*R
  k*(a*Q*P+L)+a*(D*R*(c-P)+L*(a*Q*P+(1+R)*D))

theorem determinant {a b P Q R : ℝ} (h : (a*b*P*R-1)*Q = -P*R)
    (hb : b*R = R-1) (c k L : ℝ) :
    (a*Q*P+L)*(a*(b*R*(Q-c*R)+L)+k)-a*(Q-c*R-L)^2 =
      reduced a P Q R c k L := by
  unfold reduced
  linear_combination a*(Q-c*R)*h+a*L*(Q-c*R)*hb

theorem reduce_inverse {a b P Q R : ℝ}
    (hp : (1-a)*P = 1) (hq : (1-a-b)*Q = 1) (hr : (1-b)*R = 1) :
    (a*b*P*R-1)*Q = -P*R := by
  linear_combination (1-b)*R*Q*hp + Q*hr - P*R*hq

theorem binary_form {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : 0 ≤ x*z-y^2)
    (u v : ℝ) : 0 ≤ x*u^2+2*y*u*v+z*v^2 := by
  rcases eq_or_lt_of_le hx with e|e
  · rw [← e] at h ⊢
    have hy : y = 0 := by nlinarith
    simpa [hy] using mul_nonneg hz (sq_nonneg v)
  apply nonneg_of_mul_nonneg_right _ e
  linarith only [sq_nonneg (x*u+y*v),mul_nonneg h (sq_nonneg v)]

theorem hessian_lower {u v P Q R c k L : ℝ}
    (hp : (1-u^2)*P = 1) (hq : (1-u^2-v^2)*Q = 1) (hr : (1-v^2)*R = 1)
    (ha : 0 ≤ u^2*Q*P+L)
    (hb : 0 ≤ u^2*(v^2*R*(Q-c*R)+L)+k)
    (h : 0 ≤ reduced (u^2) P Q R c k L)
    (x y : ℝ) :
    -(k*y^2) ≤ v^2*(u^2*Q*P+L)*x^2+2*u*v*(Q-c*R-L)*x*y+
       u^2*(v^2*R*(Q-c*R)+L)*y^2 := by
  have hd := determinant (reduce_inverse hp hq hr)
    (show v^2*R = R-1 by linarith only [hr]) c k L
  rw [← hd] at h
  have hm := mul_nonneg (sq_nonneg v) h
  have hh := binary_form (y:=u*v*(Q-c*R-L))
    (mul_nonneg (sq_nonneg v) ha) hb (by linarith only [hm]) x y
  linarith only [hh]

def scaled (j d c k L : ℝ) :=
  let e := 1-j*d
  let t := 1-c*(1-j)
  k*d*(j+L*(1-j)*e)+j*(t*(c*e-1)+L*(j*d^2+e*(1+d)*t))

set_option maxHeartbeats 900000 in
theorem scale_reduced {j d : ℝ} (he : 0 < 1-j*d)
    (hd : 0 < d) (hj : j < 1) (c k L : ℝ) :
    d*(1-j)*(1-j*d)*reduced (j*d) (1/(1-j*d)) (1/(d*(1-j))) (1/d) c k L =
      scaled j d c k L := by
  have h : 0 < 1-j := sub_pos.mpr hj
  unfold scaled reduced
  field_simp
  ring

theorem factor_one (j d K : ℝ) :
    scaled j d 1 (12/25*(j*d)^2) (j*d*K) =
    j^3*d*(12/25*d^2-1+K*(12/25*d*(1-j)*(1-j*d)*d^2+d^2+(1-j*d)*(1+d))) := by
  unfold scaled
  ring

theorem monotone {j d c k L T : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) (hk : 0 ≤ k)
    (hl : L ≤ T) : scaled j d c k L ≤ scaled j d c k T := by
  have h₁ : 0 ≤ 1-j*d := by nlinarith
  have h₂ : 0 ≤ 1-c*(1-j) := by nlinarith
  have h₃ : 0 ≤ 1-j := sub_nonneg.mpr hj'
  unfold scaled
  dsimp only
  linarith only [mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ k*d*(1-j)*(1-j*d)+j*(j*d^2+(1-j*d)*(1+d)*(1-c*(1-j))) by positivity)]

theorem averaged {x u : ℝ} (hx : 0 ≤ x) (hu : u^2 ≤ 1) :
    5/1000+202/1000*(3*x^2+2*x*u+u^2)/6 ≤ 53/1000+182/1000*x^2 := by
  have hu' : u ≤ 1 := by nlinarith
  linarith only [hu,mul_le_mul_of_nonneg_left hu' hx,sq_nonneg (243*x-101)]

theorem far_case {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (h : x ≤ q/(1+3*q/2)) :
    3*x*(1-3*x/4)*q^2 ≤ q^2-x^2 := by
  have hp : 0 < 1+3*q/2 := by positivity
  rw [le_div_iff₀ hp] at h
  have h' : 0 ≤ q-3*q*x/2+x := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h) h']

end CQC.Twin.Hessian
