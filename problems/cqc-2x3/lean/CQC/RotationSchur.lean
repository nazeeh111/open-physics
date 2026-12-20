import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Real coordinates for the two by two Hermitian quadratic form in the
rotated trace estimate. The upper right entry is b + i e.
-/
noncomputable section
namespace CQC.Rotation

def sq (x y : ℝ) : ℝ := x^2 + y^2

def form (a b e c x y z w : ℝ) : ℝ :=
  a * sq x y + 2*b*(x*z + y*w) + 2*e*(y*z - x*w) + c * sq z w

def det (a b e c : ℝ) : ℝ := a*c-b^2-e^2

theorem sq_nonneg_pair (x y : ℝ) : 0 ≤ sq x y :=
  add_nonneg (sq_nonneg x) (sq_nonneg y)

theorem complete (a b e c x y z w : ℝ) :
    a * form a b e c x y z w =
      sq (a*x+b*z-e*w) (a*y+e*z+b*w) + det a b e c * sq z w := by
  unfold form sq det
  ring

theorem minors {a b e c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ det a b e c) (x y z w : ℝ) :
    0 ≤ form a b e c x y z w := by
  rcases ha.eq_or_lt with h|h
  · subst a
    unfold det at hd
    have hb : b = 0 := by nlinarith [sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg b]
    simpa only [form, hb, he, mul_zero, zero_mul, zero_add] using
      mul_nonneg hc (sq_nonneg_pair z w)
  · apply nonneg_of_mul_nonneg_right _ h
    rw [complete]
    exact add_nonneg (sq_nonneg_pair _ _) (mul_nonneg hd (sq_nonneg_pair _ _))

theorem shear (a b e c t x y z w : ℝ) :
    form a b e c (x+t*z) (y+t*w) z w =
    form a (b+t*a) e (c+2*t*b+t^2*a) x y z w := by
  unfold form sq
  ring

theorem add_forms (a b e c A B E C x y z w : ℝ) :
    form (a+A) (b+B) (e+E) (c+C) x y z w =
    form a b e c x y z w + form A B E C x y z w := by
  unfold form
  ring

theorem charge {d g k a b e c : ℝ}
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (ha : d*g ≤ a) (hc : k ≤ c) (hb : sq b e ≤ d*g*k)
    (x y z w : ℝ) : 0 ≤ form a b e c x y z w := by
  have hp := mul_nonneg hd hg
  apply minors (hp.trans ha) (hk.trans hc) _ x y z w
  have h := mul_le_mul ha hc hk (hp.trans ha)
  unfold sq at hb
  unfold det
  linarith

theorem skew_reserve {a b c t p q m u v : ℝ}
    (ha : 0 ≤ a - p - t) (hc : 0 ≤ c - q - p*m^2 - t)
    (hd : (b-p*m)^2 ≤ (a-p-t)*(c-q-p*m^2-t)) :
    q*v^2 + p*(u+m*v)^2 + t*(u^2+v^2) ≤ a*u^2+2*b*u*v+c*v^2 := by
  have h := minors (b:=b-p*m) (e:=0) ha hc
    (by unfold det; linarith) u 0 v 0
  unfold form sq at h
  linarith

set_option maxHeartbeats 1000000 in
theorem schur_identity (a b e c p q x y z w X Y Z W : ℝ) :
    det (a+p) b e (c+q) *
      (form a b e c x y z w + p*sq (x-X) (y-Y) + q*sq (z-Z) (w-W)) -
    form (p*det a b e (c+q)) (p*q*b) (p*q*e) (q*det (a+p) b e c) X Y Z W =
    form (c+q) (-b) (-e) (a+p)
      ((a+p)*x+b*z-e*w-p*X) ((a+p)*y+e*z+b*w-p*Y)
      ((c+q)*z+b*x+e*y-q*Z) ((c+q)*w-e*x+b*y-q*W) := by
  unfold form sq det
  ring

theorem schur {a b e c p q : ℝ} (ha : 0 ≤ a+p) (hc : 0 ≤ c+q)
    (hd : 0 < det (a+p) b e (c+q)) (x y z w X Y Z W : ℝ) :
    form (p*det a b e (c+q)) (p*q*b) (p*q*e) (q*det (a+p) b e c) X Y Z W /
      det (a+p) b e (c+q) ≤
    form a b e c x y z w + p*sq (x-X) (y-Y) + q*sq (z-Z) (w-W) := by
  rw [div_le_iff₀ hd, mul_comm _ (det (a+p) b e (c+q)), ← sub_nonneg,
      schur_identity]
  apply minors hc ha
  simpa only [det, neg_sq, mul_comm (c+q)] using hd.le

theorem rotation_budget {theta shift loss cost old recent : ℝ}
    (hm : cost ≤ (2*theta+shift)*loss/2)
    (he : old - recent = loss/2) :
    cost + shift*(recent-old) ≤ theta*loss := by
  linear_combination hm - shift * he

end CQC.Rotation
