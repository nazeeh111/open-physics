import CQC.DiskFrame

/-! Common representation of the two scalar trials. In a forced trial the
mismatch vanishes identically and need never be evaluated numerically. -/

namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

def zeroJ := J.point 0

theorem zero_ok (w : Point) : zeroJ.Has w 0 := by
  simpa only [val_zero] using J.exact_point 0 w

structure Seed where
  X : J
  Z : J
  h : J
  q : J
  p : J
  A : J
  B : J
  C : J
  forced : Bool

namespace Seed
variable (d : Seed)

def polynomial (v : J) := d.A+d.B*v+d.C*square v
def radius := (square d.X+square d.Z).range.hi
def ready := decide (d.radius < unit)
def build (n : ℕ) : Frame :=
  let t := table (square d.X) (square d.Z) d.radius n
  let m := if d.forced then zeroJ else d.X*(d.h*t.w+d.q)-d.p
  ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,t,d.forced⟩

structure Has (w : Point) (S : Shape) : Prop where
  inside : w.Inside
  X : d.X.Has w S.X
  Z : d.Z.Has w S.Z
  h : d.h.Has w S.h
  q : d.q.Has w S.q
  p : d.forced = false → d.p.Has w S.p₁
  pi : ∀ {b : J} {a : ℝ}, b.Has w a → (d.polynomial b).Has w (S.pi a)
  forced : d.forced = true → S.delta = 0

variable {d} {w : Point} {S : Shape}

theorem Has.frame (h : d.Has w S) (hd : d.ready = true) (n : ℕ) :
    (d.build n).Has w S := by
  have hw := h.inside
  have c := table_from_range hw (square_ok hw h.X) (square_ok hw h.Z)
    (sq_nonneg _) (sq_nonneg _) (of_decide_eq_true hd) n
  refine ⟨hw,h.X,h.Z,h.h,h.q,?_,h.pi,c,h.forced⟩
  dsimp only [build]
  split
  next hf => rw [h.forced hf]; exact zero_ok _
  next hf =>
    have he : d.forced = false := by
      cases z : d.forced
      · rfl
      exact (hf z).elim
    exact (h.X.mul hw ((h.h.mul hw c.w').add h.q)).sub (h.p he)

theorem poly_ok {a b c : ℝ} (hw : w.Inside)
    (ha : d.A.Has w a) (hb : d.B.Has w b) (hc : d.C.Has w c)
    {v : J} {t : ℝ} (ht : v.Has w t) :
    (d.polynomial v).Has w (a+b*t+c*t^2) :=
  (ha.add (hb.mul hw ht)).add (hc.mul hw (square_ok hw ht))

end Seed

def Correct (check : Frame → I → Bool) :=
  ∀ (f : Frame) (i : I), check f i = true →
    ∀ (w : Point) (S : Shape) (u y : ℝ), f.Has w S → i.Has u →
      (J.zVar i).Has w u → 0 < S.Z → u^2+S.Z^2*y^2 < 1 → 0 ≤ S.E u y

def test (d : Seed) (n : ℕ) (check : Frame → I → Bool) (i : I) :=
  d.ready && check (d.build n) i

theorem test_ok {d : Seed} {n : ℕ} {check : Frame → I → Bool} {w : Point}
    {S : Shape} {i : I} {u y : ℝ} (h : Correct check) (ok : test d n check i = true)
    (e : d.Has w S) (hu : i.Has u) (hx : (J.zVar i).Has w u)
    (hz : 0 < S.Z) (hd : u^2+S.Z^2*y^2 < 1) : 0 ≤ S.E u y := by
  rw [test,Bool.and_eq_true] at ok
  exact h _ _ ok.2 w S u y (e.frame ok.1 n) hu hx hz hd

end CQC.Cover.Vertical.Arithmetic
