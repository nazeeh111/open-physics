import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
The disk support test for the two conditional means.
The series and its outward enclosures enter through explicit hypotheses.
-/
noncomputable section
namespace CQC.Cover

def vertical (h w k y T R : ℝ) := h*w*y^2*k - 2*T*y + R

/-- Contact after division by the square of the second mean. -/
theorem contact (h X u k k0 d0 W q q₁ P y : ℝ) :
    let a := u-X
    let δ := X*(h*W+q)-q₁
    let T := u*(h*X*W+q*a)-δ*a
    let R := 2*T-h*X^2*k0-2*h*X*d0*a-a^2*P
    vertical h (u^2) k y T R =
      h*(u^2*y^2*k-X^2*k0-2*X*d0*a-2*X^2*W*(y-1)) -
       a^2*P - 2*a*(q₁+q*a)*(y-1) := by
  unfold vertical
  dsimp only
  ring

/-- No cancellation by the displacement or by a conditional mean. -/
theorem value_at_one (h X u k0 k d D P : ℝ)
    (hd : u^2*k - X^2*k0 = (u^2-X^2)*d + (u^2-X^2)^2*D) :
    h*(u^2*k-X^2*k0-2*X*d*(u-X))-(u-X)^2*P =
      (u-X)^2*(h*(d+(u+X)^2*D)-P) := by
  rw [hd]
  ring

theorem first_difference (h X u W W0 D q δ : ℝ)
    (hd : W-W0 = (u^2-X^2)*D) :
    h*u^2*W - (u*(h*X*W0+q*(u-X))-δ*(u-X)) =
     (u-X)*(u*(h*(W+X*(u+X)*D)-q)+δ) := by
  rw [show W0 = W-(u^2-X^2)*D by linarith]
  ring

theorem determinant {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hm : B^2 ≤ A*C) (a b : ℝ) :
    0 ≤ A*a^2 + 2*B*a*b + C*b^2 := by
  rcases hc.eq_or_lt with h|h
  · have hb : B = 0 := by nlinarith
    rw [hb, ← h]
    simpa using mul_nonneg ha (sq_nonneg a)
  · apply nonneg_of_mul_nonneg_right _ h
    linarith [sq_nonneg (B*a+C*b), mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

theorem canceled_determinant {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hm : B^2 ≤ A*C) (a b u : ℝ) :
    0 ≤ A*a^2 + 2*(u*B)*a*b + u^2*C*b^2 := by
  linarith [determinant ha hc hm a (u*b)]

/-- The tangent at a fixed or moving value gives a homogeneous
quadratic in the displacement and the remaining vertical difference. -/
theorem support_from_tangent {h w k y r T R k₀ W a L C : ℝ}
    (hw : 0 ≤ h*w)
    (tangent : r^2*k₀ + W*(y^2-r^2) ≤ y^2*k)
    (value : vertical h w k₀ r T R = a^2*L)
    (slope : h*w*r*W - T = a*C)
    (hl : 0 ≤ L) (hk : 0 ≤ h*w*W) (hm : C^2 ≤ L*(h*w*W)) :
    0 ≤ vertical h w k y T R := by
  have t := mul_le_mul_of_nonneg_left tangent hw
  have s := congrArg (fun z => 2*z*(y-r)) slope
  dsimp only at s
  unfold vertical at value ⊢
  linarith [determinant hl hk hm a (y-r)]

theorem shifted_value (h w k₁ k₂ W t D T R a L C l : ℝ)
    (base : vertical h w k₁ 1 T R = a^2*L)
    (slope : h*w*W-T = a*C)
    (dd : (1+l*a)^2*k₂ - k₁ - W*((1+l*a)^2-1) =
        t*((1+l*a)^2-1)^2*D) :
    vertical h w k₂ (1+l*a) T R =
      a^2*(L + 2*l*C + h*w*l^2*(W + t*(2+l*a)^2*D)) := by
  have d := congrArg (fun b => h*w*b) dd
  have s := congrArg (fun b => 2*l*a*b) slope
  dsimp only at d s
  unfold vertical at base ⊢
  linarith only [d,s,base]

theorem shifted_slope (h w W₁ W₂ t D T a C l : ℝ)
    (base : h*w*W₁ - T = a*C)
    (dd : W₂-W₁ = t*((1+l*a)^2-1)*D) :
    h*w*(1+l*a)*W₂-T =
      a*(C+h*w*l*(W₂+t*(2+l*a)*D)) := by
  have d := congrArg (fun b => h*w*b) dd
  dsimp only at d
  linarith only [d,base]

theorem lower_tangent {B W R U w P c y : ℝ}
    (hw : 0 ≤ w)
    (h : W*y^2-c*B ≤ P)
    (q : 0 ≤ w*W*y^2 - 2*U*y + (R-w*c*B)) :
    0 ≤ w*P-2*U*y+R := by
  linarith [mul_le_mul_of_nonneg_left h hw]

/-- A multiplier for the physical constraint may be chosen afresh
on each interval. -/
theorem multiplier {A V U w y t : ℝ}
    (disk : w+y^2 ≤ 1) (ht : 0 ≤ t)
    (hA : 0 ≤ A+t) (hV : 0 ≤ V-t*(1-w))
    (det : U^2 ≤ (A+t)*(V-t*(1-w))) :
    0 ≤ A*y^2-2*U*y+V := by
  have q := determinant hA hV det y (-1)
  linarith [mul_le_mul_of_nonneg_left disk ht]

theorem endpoint {A V U y : ℝ} (hy : y ≤ 1)
    (hA : 0 ≤ A) (hU : A ≤ U) (hV : 2*U ≤ V+A) :
    0 ≤ A*y^2-2*U*y+V := by
  linarith [mul_nonneg hA (sq_nonneg (y-1)),
    mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hy)]

theorem physical_bound {A V U w y : ℝ}
    (disk : w+y^2 ≤ 1) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (cert : 4*U^2*(1-w) ≤ V^2) :
    0 ≤ A*y^2-2*U*y+V := by
  have hs : (2*U*y)^2 ≤ V^2 := by
    linarith [mul_le_mul_of_nonneg_left disk (sq_nonneg U)]
  have h : 2*U*y ≤ V := by nlinarith
  linarith [mul_nonneg hA (sq_nonneg y)]

end CQC.Cover
