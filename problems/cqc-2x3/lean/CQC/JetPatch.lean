import CQC.JetInputs
import CQC.TileEntry

/-! Rounding the interpolated inputs of a recorded rectangle.
The two variables of a patch are normalized coordinates in the
parent rectangle. The third variable is available for the disk test. -/
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Grid CQC.Cover.Packed

def linear (a b : ℕ) (X : J) :=
  J.fromInterval (I.rat a 100000000) + X * J.fromInterval (I.rat ((b:ℤ)-a) 100000000)

def bilinear (X Y : J) (a b d e : I) :=
  J.fromInterval a + X * J.fromInterval (d-a) + Y * J.fromInterval (b-a) +
    (X*Y) * J.fromInterval (e-b-(d-a))

def patch (X Y : J) (f : ℕ → I) (i : ℕ) :=
  bilinear X Y (f (4*i)) (f (4*i+1)) (f (4*i+2)) (f (4*i+3))

def Entry.trials (r : Entry) (X Y : J) : ℕ → J :=
  patch X Y (fun i => I.rat (signedWord r.params i) 100000000000)

def Entry.unsignedJets (r : Entry) (X Y : J) : ℕ → J :=
  patch X Y (fun i => I.rat (word 64 r.bank i) 100000000000)

variable {w : Point} {X Y : J} {u v : ℝ}

theorem linear_ok (hw : w.Inside) (hu : X.Has w u) (a b : ℕ) :
    (linear a b X).Has w (axis a b u) := by
  have ha := I.exact_rat (a : ℤ) (b := 100000000) (by decide)
  have hb := I.exact_rat ((b:ℤ)-a) (b := 100000000) (by decide)
  rw [Int.cast_sub,sub_div] at hb
  simpa only [Int.cast_natCast,Int.cast_ofNat,axis,Geometry.coord,linear] using
    (J.interval_ok w ha).add (hu.mul hw (J.interval_ok w hb))

theorem bilinear_ok (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v)
    {a b d e : I} {a' b' d' e' : ℝ}
    (ha : a.Has a') (hb : b.Has b') (hd : d.Has d') (he : e.Has e') :
    (bilinear X Y a b d e).Has w (interpolate u v a' b' d' e') :=
  (((J.interval_ok w ha).add (hu.mul hw (J.interval_ok w (hd.sub ha)))).add
    (hv.mul hw (J.interval_ok w (hb.sub ha)))).add
    ((hu.mul hw hv).mul hw (J.interval_ok w ((he.sub hb).sub (hd.sub ha))))

theorem coefficient_ok (a : ℤ) : (I.rat a 100000000000).Has ((a:ℝ)/100000000000) := by
  simpa only [Int.cast_ofNat] using I.exact_rat a (b := 100000000000) (by decide)

theorem Entry.trials_ok (r : Entry) (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v)
    (i : ℕ) : (r.trials X Y i).Has w (r.atParam u v i) :=
  bilinear_ok hw hu hv (coefficient_ok _) (coefficient_ok _) (coefficient_ok _) (coefficient_ok _)

theorem unsigned_contains (p i : ℕ) :
    (I.rat (word 64 p i) 100000000000).Has (unsigned p i) := by
  simpa only [unsigned,Int.cast_natCast] using coefficient_ok (word 64 p i)

theorem Entry.unsigned_ok (r : Entry) (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v)
    (i : ℕ) : (r.unsignedJets X Y i).Has w (scalar r.bank i u v) :=
  bilinear_ok hw hu hv (unsigned_contains _ _) (unsigned_contains _ _)
    (unsigned_contains _ _) (unsigned_contains _ _)

end CQC.Cover.Boxes.Recorded
