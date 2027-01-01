import CQC.MovingKeys

/-!
The near and gain rules share the first derivative table with the moving
rule. For gain, one additional projection gives the original contact cost k
and the displaced cost w. We retain the factor order of the dyadic products.
Every checkpoint is a theorem about the original recurrence at a specified
step. In particular the radius and table length still come from the ticket.
-/
noncomputable section
namespace CQC.Cover.Vertical.Arithmetic.Motion
open CQC.Cover.Grid
set_option maxRecDepth 65536
set_option maxHeartbeats 7800000

structure Extra where
  left : J
  right : J
  p : J
  q : J
  k : J
  rightW : J
  pW : J
  w : J

abbrev ExtraKey := J × J × J × J × J × J × J × J

noncomputable def Extra.key (v : Extra) : ExtraKey :=
  (v.left,v.right,v.p,v.q,v.k,v.rightW,v.pW,v.w)

noncomputable def Extra.unpack (v : ExtraKey) : Extra :=
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,
    v.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2⟩

theorem Extra.fromKey {v w : Extra} (h : v.key = w.key) : v = w :=
  congrArg Extra.unpack h

noncomputable def extra (t z r : J) (i : ℕ) : Extra :=
  let u := eval z t i
  let v := eval z r i
  ⟨u.left,u.right,u.p,u.q,u.k,v.right,v.p,v.w⟩

noncomputable def gainStep (t z r : J) (i : ℕ) (u : Extra) : Extra :=
  let a := z*u.left
  let b := t*u.right
  let m : J := ratio 1 (2*i+3)
  let c : J := ratio 79 100
  let rw' := r*u.rightW
  ⟨a,b,(z+t)*u.p+b,(z+t)*u.q+a,
    u.k+((u.p+u.q)*ratio 1 (i+2)-c*u.right)*m,
    rw',(z+r)*u.pW+rw',u.w+(u.pW-c*ratio (i+1) 1*u.rightW)*m⟩

theorem advance_extra {t z r : J} {i n : ℕ} {v w : Extra}
    (h : extra t z r i = v) (next : block (gainStep t z r) i v n = w) :
    extra t z r (i+n) = w := by
  rw [split (gainStep t z r) (extra t z r) (fun _ => rfl),h,next]

/-- The field d of the secondary table is unused in both tests. -/
noncomputable def projected (f : Frame) (u : J) (a : ℤ) (n : ℕ) (v : Forward)
    (k : J) : Contact :=
  let w := widen v.w (tail a n)
  let d := widen v.m (slopeTail a n)
  ⟨f.h*(f.costs.d+square (u+f.X)*v.f)-f.pi (u-f.X),
    f.h*(w+f.X*(u+f.X)*d)-f.q,⟨k,w,w⟩⟩

noncomputable def nearVerdict (f : Frame) (u : J) (a : ℤ) (n : ℕ)
    (v : Forward) : Bool :=
  let p := projected f u a n v v.w
  admissible f u a && certified p.lower && enough f u p p.costs.w

noncomputable def gainVerdict (f : Frame) (u : J) (a : ℤ) (n : ℕ) (b : ℤ)
    (v : Forward) (j : Extra) : Bool :=
  let p := projected f u a n v (widen j.k (tail a n))
  let r := J.point b
  let w := widen j.w (tail a n)
  let bound := p.costs.w+square (J.point unit+r)*(p.costs.w-p.costs.k)
  admissible f u a && decide (0 ≤ b) && decide (b ≤ unit) && certified p.lower &&
    certified (f.target u-f.h*square u*r*w) && enough f u p bound

theorem finish_near {f : Frame} {u : J} {a : ℤ} {n : ℕ} {v : Forward}
    (h : source (square f.X) (square f.Z) (square u) n = v) :
    near f u a n = nearVerdict f u a n v := by
  rw [← h]
  rfl

theorem finish_gain {f : Frame} {u : J} {a b : ℤ} {n : ℕ} {v : Forward} {j : Extra}
    (h : source (square f.X) (square f.Z) (square u) n = v)
    (d : extra (square f.Z) (square u) (square f.Z*square (J.point b)) n = j) :
    gain f u a n b = gainVerdict f u a n b v j := by
  rw [← h,← d]
  rfl

theorem probe_near {f : Frame} {i : I} {a : ℤ} {n : ℕ} {v : Forward}
    (h : source (square f.X) (square f.Z) (square (J.zVar i)) n = v)
    (yes : nearVerdict f (J.zVar i) a n v = true) :
    Probe.check (.near a n) f i = true :=
  (finish_near (a := a) (f := f) (u := J.zVar i) h).trans yes

theorem probe_gain {f : Frame} {i : I} {a b : ℤ} {n : ℕ} {v : Forward} {j : Extra}
    (h : source (square f.X) (square f.Z) (square (J.zVar i)) n = v)
    (d : extra (square f.Z) (square (J.zVar i)) (square f.Z*square (J.point b)) n = j)
    (yes : gainVerdict f (J.zVar i) a n b v j = true) :
    Probe.check (.gain a n b) f i = true :=
  (finish_gain (a := a) (f := f) (u := J.zVar i) h d).trans yes

end CQC.Cover.Vertical.Arithmetic.Motion
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.Extra.fromKey
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.advance_extra
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.finish_near
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.finish_gain
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.probe_near
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.probe_gain
