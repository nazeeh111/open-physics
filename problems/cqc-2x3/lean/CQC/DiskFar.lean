import CQC.DiskSafe

/-! A computable far test. An exactly vanishing mismatch permits a
common square factor in the determinant. No division by that factor
is needed, so the cancellation also applies at horizontal coordinate zero. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid CQC.Cover.Vertical.Horizontal

inductive Far where
  | direct (rule : Rule)
  | cancel

def line (x : J) (a b : ℤ) := J.point a + J.point b*x

def fits (d : Strip) (i : I) : Bool :=
  decide (d.lo ≤ (i*i).lo) && decide ((i*i).hi ≤ d.hi) && d.valid

def far (f : Frame) (i : I) (d : Strip) (mode : Far) : Bool :=
  let u := J.zVar i
  let t := square u
  let low := line t d.base d.gain
  let high := line t d.cost d.extra
  let v := square f.Z*f.rhs u-f.h*t*high
  fits d i && decide (0 < f.h.range.lo) &&
    match mode with
    | .direct r => r.check t (f.h*t*low) (f.Z*f.target u) v
    | .cancel => f.forced && certified low && certified v &&
        certified (f.h*low*v-square (f.Z*f.head u))

variable {w : Point} {u : J} {x y : ℝ} {d : Strip} {i : I}

theorem line_ok (hw : w.Inside) (h : u.Has w x) (a b : ℤ) :
    (line u a b).Has w (val a+val b*x) :=
  (J.exact_point a w).add ((J.exact_point b w).mul hw h)

theorem fits_ok (h : fits d i = true) (hi : i.Has x) :
    Minorant (x^2) (d.lower (x^2)) (d.upper (x^2)) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := hi.mul hi
  rw [← sq] at ht
  exact d.sound h.2 ((val_le.mpr h.1.1).trans ht.1) (ht.2.trans (val_le.mpr h.1.2))

private theorem cancelled {a b t v : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (h : t^2 ≤ a*b*v) (x : ℝ) :
    Safe (x^2) (a*x^2*b) (x*t) v := by
  apply Safe.schur 0 le_rfl
  · simpa only [add_zero] using mul_nonneg (mul_nonneg ha.le (sq_nonneg x)) hb
  · simpa only [zero_mul,sub_zero] using hv
  rw [zero_mul,sub_zero,add_zero,mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem far_ok {f : Frame} {S : Shape} {mode : Far} (e : f.Has w S)
    (hi : i.Has x) (hu : (J.zVar i).Has w x)
    (hz : 0 < S.Z) (hy : x^2+S.Z^2*y^2 < 1)
    (h : far f i d mode = true) : 0 ≤ S.E x y := by
  simp only [far,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := e.positive h.1.2
  have hw := e.inside
  have t := square_ok hw hu
  have a := line_ok hw t d.base d.gain
  have b := line_ok hw t d.cost d.extra
  have v := ((square_ok hw e.Z).mul hw (e.rhs hu)).sub ((e.h.mul hw t).mul hw b)
  apply Shape.far hh hz hy (fits_ok h.1.1 hi)
  have q := h.2
  cases mode with
  | direct r =>
    exact Rule.sound hw t ((e.h.mul hw t).mul hw a) (e.Z.mul hw (e.target hu)) v q
  | cancel =>
    simp only [Bool.and_eq_true] at q
    have p := e.Z.mul hw (e.head hu)
    have k := compare hw (square_ok hw p) ((e.h.mul hw a).mul hw v) q.2
    rw [Shape.T,e.forced q.1.1.1,zero_mul,sub_zero,← mul_assoc S.Z,
      mul_comm S.Z x,mul_assoc x S.Z]
    exact cancelled hh (nn hw a q.1.1.2) (nn hw v q.1.2) k x

end CQC.Cover.Vertical.Arithmetic
