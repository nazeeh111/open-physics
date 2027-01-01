import CQC.DiskProbe

/-! Checkpoints for a moving vertical tangent. Only the components used
by this probe are retained. The two blocks use the original order of
multiplication, since each dyadic product is rounded. Projection and
advancement commute by definitional equality. -/
noncomputable section
namespace CQC.Cover.Vertical.Arithmetic.Motion
open CQC.Cover.Grid
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

/-- The last three entries supply just the w cost of a second table. -/
structure Forward where
  left : J
  right : J
  p : J
  q : J
  two : J
  second : J
  dx : J
  f : J
  m : J
  rightW : J
  pW : J
  w : J

structure Reverse where
  left : J
  q : J
  one : J
  two : J
  second : J
  dy : J
  g : J
  n : J
  rightW : J
  pW : J
  w : J

noncomputable def source (s t z : J) (i : ℕ) : Forward :=
  let v := diff s t z i
  let w := eval z t i
  ⟨v.base.left,v.base.right,v.base.p,v.base.q,v.two,v.second,v.dx,v.f,v.m,
    w.right,w.p,w.w⟩

noncomputable def displaced (t z r : J) (i : ℕ) : Reverse :=
  let v := diff t z r i
  let w := eval z r i
  ⟨v.base.left,v.base.q,v.one,v.two,v.second,v.dy,v.g,v.n,w.right,w.p,w.w⟩

noncomputable def forward (s t z : J) (i : ℕ) (v : Forward) : Forward :=
  let left := s*v.left
  let right := t*v.right
  let u := z*v.two + ratio (i+1) 1*v.left
  let e : J := ratio 1 (2*i+3)
  let c : J := ratio 79 100
  let q := (s+t)*v.q+left
  let rw' := t*v.rightW
  ⟨left,right,(s+t)*v.p+right,q,u,
    (z+t)*v.second+ratio (i+2) 1*v.q+u,
    (z+t)*v.dx+v.p,
    v.f+v.second*ratio 1 (i+2)*e,v.m+v.dx*e,
    rw',(z+t)*v.pW+rw',v.w+(v.pW-c*ratio (i+1) 1*v.rightW)*e⟩

noncomputable def reverseStep (t z r : J) (i : ℕ) (v : Reverse) : Reverse :=
  let left := t*v.left
  let x := r*v.one+v.left
  let y := r*v.two+ratio (i+1) 1*v.left
  let e : J := ratio 1 (2*i+3)
  let c : J := ratio 79 100
  let rw' := r*v.rightW
  ⟨left,(t+z)*v.q+left,x,y,
    (r+z)*v.second+ratio (i+2) 1*v.q+y,(z+r)*v.dy+v.q+x,
    v.g+(v.second*ratio 1 (i+2)-c*v.two)*e,
    v.n+(v.dy-c*ratio (i+1) 1*v.one)*e,
    rw',(z+r)*v.pW+rw',v.w+(v.pW-c*ratio (i+1) 1*v.rightW)*e⟩

noncomputable def block {α : Type} (tick : ℕ → α → α) (i : ℕ) (v : α) (n : ℕ) : α :=
  Nat.rec (motive := fun _ => α) v (fun k w => tick (i+k) w) n

theorem split {α : Type} (tick : ℕ → α → α) (valAt : ℕ → α)
    (step_eq : ∀ j, valAt (j+1) = tick j (valAt j)) (i n : ℕ) :
    valAt (i+n) = block tick i (valAt i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,step_eq,ih]
    rfl

theorem advance_forward {s t z : J} {i n : ℕ} {v w : Forward}
    (h : source s t z i = v) (next : block (forward s t z) i v n = w) :
    source s t z (i+n) = w := by
  rw [split (forward s t z) (source s t z) (fun _ => rfl),h,next]

theorem advance_reverse {t z r : J} {i n : ℕ} {v w : Reverse}
    (h : displaced t z r i = v) (next : block (reverseStep t z r) i v n = w) :
    displaced t z r (i+n) = w := by
  rw [split (reverseStep t z r) (displaced t z r) (fun _ => rfl),h,next]

/-- The displacement is squared before it is used in the second series. -/
noncomputable def verdict (f : Frame) (u : J) (a : ℤ) (n k : ℕ) (b : ℤ)
    (v : Forward) (j : Reverse) : Bool :=
  let d := J.point b
  let r := shifted f u d
  let t := square f.Z
  let z := square u
  let w := widen v.w (tail a n)
  let m := widen j.w (tail a k)
  let lower := f.h*(f.costs.d+square (u+f.X)*v.f)-f.pi (u-f.X)
  let cross := f.h*(w+f.X*(u+f.X)*widen v.m (slopeTail a n))-f.q
  let g := u*cross+f.mismatch
  let q := two+d*(u-f.X)
  let h := f.h*z
  let amt := lower+two*d*g+h*square d*(w+t*square q*j.g)
  let l := g+h*d*(m+t*q*widen j.n (slopeTail a k))
  admissible f u a && decide ((z+r).range.hi ≤ a) && certified amt &&
    certified (amt*(h*m)-square l)

theorem finish {f : Frame} {u : J} {a b : ℤ} {n k : ℕ} {v : Forward} {j : Reverse}
    (h : source (square f.X) (square f.Z) (square u) n = v)
    (d : displaced (square f.Z) (square u) (shifted f u (J.point b)) k = j) :
    moving f u a n k b = verdict f u a n k b v j := by
  rw [← h,← d]
  rfl

theorem probe {f : Frame} {i : I} {a b : ℤ} {n k : ℕ} {v : Forward} {j : Reverse}
    (h : source (square f.X) (square f.Z) (square (J.zVar i)) n = v)
    (d : displaced (square f.Z) (square (J.zVar i))
      (shifted f (J.zVar i) (J.point b)) k = j)
    (yes : verdict f (J.zVar i) a n k b v j = true) :
    Probe.check (.moving a n k b) f i = true :=
  (finish (a := a) (f := f) (u := J.zVar i) h d).trans yes

end CQC.Cover.Vertical.Arithmetic.Motion
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.split
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.advance_forward
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.advance_reverse
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.finish
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.probe
