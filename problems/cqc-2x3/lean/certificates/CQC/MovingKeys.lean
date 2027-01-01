import CQC.MovingCheckpoint

/-! Tuple tests use only the existing equality decision for a quadratic
enclosure, and joining the tests reconstructs every intermediate field.
Each statement allows arbitrary order and arbitrary starting values. -/
noncomputable section
namespace CQC.Cover.Vertical.Arithmetic.Motion
open CQC.Cover.Grid
set_option maxRecDepth 131072
set_option maxHeartbeats 3800000

abbrev ForwardKey := J × J × J × J × J × J × J × J × J × J × J × J

noncomputable def Forward.key (p : Forward) : ForwardKey :=
  (p.left,p.right,p.p,p.q,p.two,p.second,p.dx,p.f,p.m,p.rightW,p.pW,p.w)

noncomputable def Forward.unpack (p : ForwardKey) : Forward :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.2.2⟩

theorem Forward.fromKey {v w : Forward} (h : v.key = w.key) : v = w :=
  congrArg Forward.unpack h

abbrev ReverseKey := J × J × J × J × J × J × J × J × J × J × J

noncomputable def Reverse.key (p : Reverse) : ReverseKey :=
  (p.left,p.q,p.one,p.two,p.second,p.dy,p.g,p.n,p.rightW,p.pW,p.w)

noncomputable def Reverse.unpack (p : ReverseKey) : Reverse :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.2⟩

theorem Reverse.fromKey {v w : Reverse} (h : v.key = w.key) : v = w :=
  congrArg Reverse.unpack h

end CQC.Cover.Vertical.Arithmetic.Motion
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.Forward.fromKey
#print axioms CQC.Cover.Vertical.Arithmetic.Motion.Reverse.fromKey
