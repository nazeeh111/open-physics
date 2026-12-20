import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The univariate tests for the real symmetric matrices on a spectral plane.
All interval arguments include a singleton interval. -/

noncomputable section
namespace CQC.Twin

theorem line_pos {a b l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (fl : 0 < a + l*b) (fr : 0 < a + r*b) : 0 < a + t*b := by
  rcases le_total 0 b with hb|hb
  · linarith only [fl,mul_le_mul_of_nonneg_right hl hb]
  · linarith only [fr,mul_le_mul_of_nonpos_right hr hb]

theorem line_nonneg {a b l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (fl : 0 ≤ a + l*b) (fr : 0 ≤ a + r*b) : 0 ≤ a + t*b := by
  rcases le_total 0 b with hb|hb
  · linarith only [fl,mul_le_mul_of_nonneg_right hl hb]
  · linarith only [fr,mul_le_mul_of_nonpos_right hr hb]

def poly (u v p t : ℝ) := u+t*(v+t*p)

theorem bernstein (u v p l r t : ℝ) :
    (r-l)^2 * poly u v p t =
    (r-t)^2 * poly u v p l + (t-l)^2 * poly u v p r +
       (r-t)*(t-l)*(2*u+(l+r)*v+2*l*r*p) := by
  unfold poly
  ring

theorem chord (u v p l r t : ℝ) :
    (r-l)*poly u v p t =
    (r-t)*poly u v p l + (t-l)*poly u v p r -
       p*(r-t)*(t-l)*(r-l) := by
  unfold poly
  ring

theorem poly_nonneg {u v p l r t : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (fl : 0 ≤ poly u v p l) (fr : 0 ≤ poly u v p r)
    (fm : p ≤ 0 ∨ 0 ≤ 2*u+(l+r)*v+2*l*r*p) : 0 ≤ poly u v p t := by
  rcases eq_or_lt_of_le (hl.trans hr) with e|e
  · rw [le_antisymm (hr.trans e.ge) hl]
    exact fl
  have a : 0 ≤ r-t := sub_nonneg.mpr hr
  have b : 0 ≤ t-l := sub_nonneg.mpr hl
  have c : 0 < r-l := sub_pos.mpr e
  rcases fm with h|h
  · apply nonneg_of_mul_nonneg_right _ c
    rw [chord,sub_eq_add_neg,← neg_mul,← neg_mul,← neg_mul]
    have h' : 0 ≤ -p := neg_nonneg.mpr h
    positivity
  · apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos c)
    rw [bernstein]
    positivity

def quad (a b c d e f x y z : ℝ) :=
  a*x^2+2*b*x*y+c*y^2+2*d*x*z+2*e*y*z+f*z^2

def det (a b c d e f : ℝ) :=
  (a*c-b^2)*f-c*d^2-e*(a*e-2*b*d)

theorem schur_identity (a b c d e f x y z : ℝ) :
    a*(a*c-b^2)*quad a b c d e f x y z =
      (a*c-b^2)*(a*x+b*y+d*z)^2 +
      ((a*c-b^2)*y+(a*e-b*d)*z)^2 + a*det a b c d e f*z^2 := by
  unfold quad det
  ring

theorem schur {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < a*c-b^2)
    (hd : 0 ≤ det a b c d e f) (x y z : ℝ) : 0 ≤ quad a b c d e f x y z := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
  rw [schur_identity]
  positivity

structure Pencil where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ

namespace Pencil

def M (A : Pencil) := A.a*A.c
def W (A : Pencil) := A.h*A.a-A.b^2
def U (A : Pencil) := (A.a*A.f-A.d^2)*A.c
def V (A : Pencil) := A.g*A.M+A.W*A.f-A.h*A.d^2-A.e*(A.a*A.e-2*A.b*A.d)
def P (A : Pencil) := A.g*A.W

def form (A : Pencil) (s x y z : ℝ) :=
  quad A.a (s*A.b) (A.c+s^2*A.h) A.d (s*A.e) (A.f+s^2*A.g) x y z

structure Pass (A : Pencil) (l r : ℝ) : Prop where
  pos : 0 < A.a
  first : 0 < A.M + l*A.W
  last : 0 < A.M + r*A.W
  left : 0 ≤ poly A.U A.V A.P l
  right : 0 ≤ poly A.U A.V A.P r
  middle : A.P ≤ 0 ∨ 0 ≤ 2*A.U+(l+r)*A.V+2*l*r*A.P

theorem minor (A : Pencil) (s : ℝ) :
    A.a*(A.c+s^2*A.h)-(s*A.b)^2 = A.M + s^2*A.W := by
  unfold M W
  ring

theorem det_poly (A : Pencil) (s : ℝ) :
    det A.a (s*A.b) (A.c+s^2*A.h) A.d (s*A.e) (A.f+s^2*A.g) =
      poly A.U A.V A.P (s^2) := by
  unfold det U V P M W poly
  ring

theorem Pass.nonneg {A : Pencil} {l r s : ℝ} (h : A.Pass l r)
    (hl : l ≤ s^2) (hr : s^2 ≤ r) (x y z : ℝ) : 0 ≤ A.form s x y z := by
  unfold form
  apply schur h.pos
  · rw [minor]
    exact line_pos hl hr h.first h.last
  · rw [det_poly]
    exact poly_nonneg hl hr h.left h.right h.middle

end Pencil
end CQC.Twin
