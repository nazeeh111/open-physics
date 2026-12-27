import CQC.DiskFrame
import CQC.DiskDiff
import CQC.DiskRatio

/-! Contact enclosures. An upper bound for both radii supplies all
geometric remainders. Each slope in the enclosed interval is covered,
including at a double or reflected contact. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid

structure Contact where
  lower : J
  cross : J
  costs : Table

def contact (f : Frame) (u : J) (a : ℤ) (n : ℕ) : Contact :=
  let s := square f.X
  let t := square f.Z
  let b := square u
  let r := diff s t b n
  let c := table b t a n
  let d := widen r.m (slopeTail a n)
  ⟨f.h*(f.costs.d+square (u+f.X)*r.f)-f.pi (u-f.X),
    f.h*(c.w+f.X*(u+f.X)*d)-f.q,c⟩

def admissible (f : Frame) (u : J) (a : ℤ) : Bool :=
  decide (0 < f.h.range.lo) && decide (a < unit) &&
    decide ((square f.X+square f.Z).range.hi ≤ a) &&
    decide ((square u+square f.Z).range.hi ≤ a)

structure Conditions (S : Shape) (x : ℝ) (a : ℤ) : Prop where
  pos : 0 < S.h
  lt : a < unit
  source : S.X^2+S.Z^2 ≤ val a
  dest : x^2+S.Z^2 ≤ val a

theorem radius_lt {a : ℤ} (h : a < unit) : val a < 1 := by
  rw [← val_unit]
  exact lt_of_not_ge (fun e => (not_le.mpr h) (val_le.mp e))

structure Contact.Has (p : Contact) (w : Point) (S : Shape) (x : ℝ) (a : ℤ) (n : ℕ) : Prop where
  lower : p.lower.Has w (S.lowerL x n)
  cross : ∀ {m : ℝ}, S.validM x (val a) n m → p.cross.Has w (S.crossSlope x m)
  costs : p.costs.Has w (x^2) (S.Z^2)

variable {f : Frame} {S : Shape} {w : Point} {u : J} {x y : ℝ} {a : ℤ} {n : ℕ}

theorem conditions (e : f.Has w S) (hu : u.Has w x)
    (h : admissible f u a = true) : Conditions S x a := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw := e.inside
  have t := square_ok hw e.Z
  exact ⟨e.positive h.1.1.1,h.1.1.2,
    (((square_ok hw e.X).add t).range hw).2.trans (val_le.mpr h.1.2),
    (((square_ok hw hu).add t).range hw).2.trans (val_le.mpr h.2)⟩

theorem contact_ok (e : f.Has w S) (hu : u.Has w x) (h : Conditions S x a) (n : ℕ) :
    (contact f u a n).Has w S x a n := by
  have hw := e.inside
  have t := square_ok hw e.Z
  have b := square_ok hw hu
  have r := diff_ok hw (square_ok hw e.X) t b n
  have c := table_ok hw b t (sq_nonneg _) (sq_nonneg _) h.dest h.lt n
  have g := hu.add e.X
  refine ⟨(e.h.mul hw (e.costs.d.add ((square_ok hw g).mul hw r.f))).sub
    (e.pi (hu.sub e.X)),?_,c⟩
  intro m hm
  have d := widen_ok (x := m) r.m (slope_tail_ok h.lt n) hm
  exact (e.h.mul hw (c.w'.add ((e.X.mul hw g).mul hw d))).sub e.q

def grad (f : Frame) (u : J) (p : Contact) := u*p.cross+f.mismatch

def enough (f : Frame) (u : J) (p : Contact) (v : J) :=
  if f.forced then certified (p.lower*(f.h*v)-square p.cross)
  else certified (p.lower*(f.h*square u*v)-square (grad f u p))

theorem enough_ok {p : Contact} {v : J} {z : ℝ}
    (e : f.Has w S) (hu : u.Has w x) (k : p.Has w S x a n)
    (hv : v.Has w z) (h : enough f u p v = true)
    (m : ℝ) (hm : S.validM x (val a) n m) :
    (S.gradient x m)^2 ≤ S.lowerL x n*(S.h*x^2*z) := by
  have hw := e.inside
  have hc := k.cross hm
  rw [enough] at h
  split at h
  next hf =>
    have hd := compare hw (square_ok hw hc) (k.lower.mul hw (e.h.mul hw hv)) h
    rw [Shape.gradient,e.forced hf,add_zero,mul_pow]
    exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by ring)
  exact compare hw (square_ok hw ((hu.mul hw hc).add e.mismatch))
    (k.lower.mul hw ((e.h.mul hw (square_ok hw hu)).mul hw hv)) h

def near (f : Frame) (u : J) (a : ℤ) (n : ℕ) :=
  let p := contact f u a n
  admissible f u a && certified p.lower && enough f u p p.costs.w

theorem near_ok (e : f.Has w S) (hu : u.Has w x) (hz : 0 < S.Z)
    (hy : x^2+S.Z^2*y^2 < 1) (h : near f u a n = true) : 0 ≤ S.E x y := by
  simp only [near,Bool.and_eq_true] at h
  have hd := conditions e hu h.1.1
  have k := contact_ok e hu hd n
  exact Shape.truncated_near hd.pos hz hd.source hd.dest (radius_lt hd.lt) hy n
    (nn e.inside k.lower h.1.2) (enough_ok e hu k k.costs.w' h.2)

end CQC.Cover.Vertical.Arithmetic
