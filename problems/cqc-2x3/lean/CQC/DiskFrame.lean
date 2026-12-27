import CQC.DiskEnclose
import CQC.DiskStrip

/-! Coordinate models used for a whole vertical line. Every arithmetic
operation is performed at the same point of the normalized cube. The
bound at the contact is shared by all probes of the horizontal variable. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def square (x : J) := x*x
def two := J.point (unit+unit)
def certified (x : J) := decide (0 ≤ x.range.lo)

variable {w : Point} {x y : ℝ} {a b : J}

theorem square_ok (hw : w.Inside) (h : a.Has w x) : (square a).Has w (x^2) := by
  rw [sq]
  exact h.mul hw h

theorem two_ok (w : Point) : two.Has w 2 := by
  simpa only [two,val_add,val_unit,one_add_one_eq_two] using J.exact_point (unit+unit) w

theorem nn (hw : w.Inside) (h : a.Has w x) (e : certified a = true) : 0 ≤ x :=
  h.nonnegative hw (of_decide_eq_true e)

theorem compare (hw : w.Inside) (ha : a.Has w x) (hb : b.Has w y)
    (e : certified (b-a) = true) : x ≤ y :=
  sub_nonneg.mp (nn hw (hb.sub ha) e)

structure Frame where
  X : J
  Z : J
  h : J
  q : J
  mismatch : J
  pi : J → J
  costs : Table
  forced : Bool

namespace Frame
variable (f : Frame)

def head (u : J) := f.h*f.X*f.costs.w+f.q*(u-f.X)
def target (u : J) := u*f.head u-f.mismatch*(u-f.X)
def rhs (u : J) :=
  let a := u-f.X
  two*f.target u-f.h*square f.X*f.costs.k-two*f.h*f.X*f.costs.d*a-square a*f.pi a

structure Has (w : Point) (S : Shape) : Prop where
  inside : w.Inside
  X : f.X.Has w S.X
  Z : f.Z.Has w S.Z
  h : f.h.Has w S.h
  q : f.q.Has w S.q
  mismatch : f.mismatch.Has w S.delta
  pi : ∀ {b : J} {a : ℝ}, b.Has w a → (f.pi b).Has w (S.pi a)
  costs : f.costs.Has w (S.X^2) (S.Z^2)
  forced : f.forced = true → S.delta = 0

variable {f} {S : Shape} {u : J}

theorem Has.head (e : f.Has w S) (h : u.Has w x) :
    (f.head u).Has w (S.h*S.X*W (S.X^2) (S.Z^2)+S.q*(x-S.X)) :=
  ((e.h.mul e.inside e.X).mul e.inside e.costs.w').add (e.q.mul e.inside (h.sub e.X))

theorem Has.target (e : f.Has w S) (h : u.Has w x) :
    (f.target u).Has w (S.T x) :=
  (h.mul e.inside (e.head h)).sub (e.mismatch.mul e.inside (h.sub e.X))

theorem Has.rhs (e : f.Has w S) (h : u.Has w x) :
    (f.rhs u).Has w (S.B x) := by
  have p := e.inside
  have a := h.sub e.X
  have h₀ := ((two_ok _).mul p (e.target h)).sub
    ((e.h.mul p (square_ok p e.X)).mul p e.costs.k)
  have h₁ := ((((two_ok _).mul p e.h).mul p e.X).mul p e.costs.d).mul p a
  exact (h₀.sub h₁).sub ((square_ok p a).mul p (e.pi a))

theorem Has.contact (e : f.Has w S) (h : u.Has w x) (he : f.forced = true) :
    (u*f.head u).Has w (S.T x) := by
  rw [Shape.T,e.forced he,zero_mul,sub_zero]
  exact h.mul e.inside (e.head h)

theorem Has.positive (e : f.Has w S) (h : 0 < f.h.range.lo) : 0 < S.h :=
  e.h.positive e.inside h

end Frame
end CQC.Cover.Vertical.Arithmetic
