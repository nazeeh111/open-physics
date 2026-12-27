import CQC.DiskFar
import CQC.DiskGain
import CQC.DiskShift
import CQC.DiskSeed
import CQC.DiskRelative
import CQC.DiskRimArithmetic
import CQC.DiskAmplify

/-! The same choice of certified horizontal interval can use a far
test, a contact estimate, a moving tangent or a reciprocal bound.
The choice and the truncation orders are data and receive no a priori accuracy assumption. -/
namespace CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Grid CQC.Cover.Vertical.Horizontal

inductive Probe where
  | far (d : Strip) (mode : Far)
  | near (radius : ℤ) (order : ℕ)
  | gain (radius : ℤ) (order : ℕ) (ratio : ℤ)
  | moving (radius : ℤ) (order second : ℕ) (slope : ℤ)
  | relative (d : Strip)
  | rim
  | elementary
  | scaled (multiplier : ℤ) (rule : Probe)

namespace Probe

def check (p : Probe) (f : Frame) (i : I) : Bool :=
  match p with
  | .far d mode => Arithmetic.far f i d mode
  | .near r n => Arithmetic.near f (J.zVar i) r n
  | .gain r n t => Arithmetic.gain f (J.zVar i) r n t
  | .moving r n k t => Arithmetic.moving f (J.zVar i) r n k t
  | .relative d => Arithmetic.relative d f i
  | .rim => rimCheck f i
  | .elementary => Arithmetic.elementary f i
  | .scaled k q => Arithmetic.scaled k (check q) f i

theorem sound (p : Probe) : Correct p.check := by
  induction p with
  | far d mode =>
    intro f i h w S u y e hi hu hz hd
    exact far_ok (d := d) (mode := mode) e hi hu hz hd h
  | near r n =>
    intro f i h w S u y e _ hu hz hd
    exact near_ok (a := r) (n := n) e hu hz hd h
  | gain r n b =>
    intro f i h w S u y e _ hu hz hd
    exact gain_ok (a := r) (n := n) (b := b) e hu hz hd h
  | moving r n k b =>
    intro f i h w S u y e _ hu hz hd
    exact moving_ok (a := r) (n := n) (k := k) (b := b) e hu hz hd h
  | relative d => exact relative_correct d
  | rim => exact rim_correct
  | elementary => exact elementary_ok
  | scaled k q ih => exact scaled_ok ih k

end Probe

structure Ticket where
  order : ℕ
  probe : Probe

def Ticket.applies (t : Ticket) (d : Seed) (i : I) :=
  test d t.order t.probe.check i

theorem Ticket.sound {t : Ticket} {d : Seed} {i : I} (h : t.applies d i = true)
    {w : Point} {S : Shape} {x y : ℝ} (e : d.Has w S)
    (hi : i.Has x) (hx : (J.zVar i).Has w x) (hz : 0 < S.Z)
    (hd : x^2+S.Z^2*y^2 < 1) : 0 ≤ S.E x y :=
  test_ok (n := t.order) t.probe.sound h e hi hx hz hd

end CQC.Cover.Vertical.Arithmetic
