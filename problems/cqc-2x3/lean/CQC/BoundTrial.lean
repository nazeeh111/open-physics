import CQC.UnitPlan
import CQC.BoundColumns

/-! Pointwise correctness of the trial expressions on a zone.
Only integer jet projections are needed by a subsequent test. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

variable {V : Zone}

def two : Bound V := Bound.fraction 2 1
def third (a : Bound V) := a*Bound.fraction 1 3
def half (a : Bound V) := a*Bound.fraction 1 2
def c : Bound V := Bound.fraction 79 100
def sq (a : Bound V) : Bound V := a*a
def initial (L : Frame V) (m : Moments V) (h μ ν P Y U v a : Bound V) :=
  h • square (L 1) -
  (two : Bound V) • (μ • square (L 1) + ν • cross (L 1) (L 3)) +
  (P • square (L 0) + Y • cross (L 0) (L 2) + U • square (L 2)) -
  (c : Bound V) • (form L m.U + (v • form L m.V + third (two*a) • cross (L 0) (vector L m.j)))

def direction (L : Frame V) (m : Moments V) (h μ ν p q s z d e r : Bound V) :=
  h • L 1 - (μ • L 1 + ν • L 3) - (p • L 0 + q • L 2) +
  (c*s) • ((-z*d*m.h) • L 0 + d • vector L m.j + e • vector L m.l) +
  (half c : Bound V) • (r • product L m.V + (third two : Bound V) • firstRow L m.j)

variable (t : V.Domain)

@[simp] theorem two_at_real : (two : Bound V).real t = 2 := by
  rw [two,Bound.real_fraction]
  norm_num

@[simp] theorem third_at (a : Bound V) : (third a).real t = a.real t/3 := by
  rw [third,Bound.real_mul,Bound.real_fraction]
  push_cast
  ring

@[simp] theorem half_at (a : Bound V) : (half a).real t = a.real t/2 := by
  rw [half,Bound.real_mul,Bound.real_fraction]
  push_cast
  ring

@[simp] theorem c_at : (c : Bound V).real t = 79/100 := by
  rw [c,Bound.real_fraction]
  norm_num

@[simp] theorem sq_at (a : Bound V) : (sq a).real t = a.real t^2 := by
  rw [sq,Bound.real_mul,pow_two]

@[simp] theorem initial_at (L : Frame V) (m : Moments V) (h μ ν P Y U v a : Bound V) :
    mat t (initial L m h μ ν P Y U v a) =
    Raw.initial (mat t L) (atData t m) (h.real t) (μ.real t) (ν.real t)
      (P.real t) (Y.real t) (U.real t) (v.real t) (a.real t) := by
  simp only [initial,mat_add,mat_sub,mat_scale,square_at,cross_at,form_at,vector_at,row_at,
    third_at,two_at_real,c_at,Bound.real_mul]
  rfl

@[simp] theorem direction_at (L : Frame V) (m : Moments V)
    (h μ ν p q s z d e r : Bound V) :
    vec t (direction L m h μ ν p q s z d e r) =
    Raw.direction (mat t L) (atData t m) (h.real t) (μ.real t) (ν.real t)
      (p.real t) (q.real t) (s.real t) (z.real t) (d.real t) (e.real t) (r.real t) := by
  simp only [direction,vec_add,vec_sub,vec_scale,vector_at,first_at,product_at,row_at,
    third_at,half_at,two_at_real,c_at,Bound.real_mul,Bound.real_neg]
  rfl

end CQC.Cover.Boxes.Enclose
