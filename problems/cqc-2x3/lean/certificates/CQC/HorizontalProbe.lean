import CQC.HorizontalRoll
import CQC.DiskProbe

/-! Drop-in horizontal arithmetic for both types of far test, including
recursive scaling. The frame and all further conditions are unchanged. -/
noncomputable section
namespace CQC.Cover.Vertical.Horizontal.Fast
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

noncomputable def fitsHere (d : Strip) (i : I) :=
  decide (d.lo ≤ (i*i).lo) && decide ((i*i).hi ≤ d.hi) && valid d

noncomputable def distant (d : Strip) (mode : Far) (f : Frame) (i : I) :=
  let u := J.zVar i
  let t := square u
  let low := line t d.base d.gain
  let high := line t d.cost d.extra
  let v := square f.Z*f.rhs u-f.h*t*high
  fitsHere d i && decide (0 < f.h.range.lo) &&
    Far.casesOn (motive := fun _ => Bool) mode
      (fun r => r.check t (f.h*t*low) (f.Z*f.target u) v)
      (f.forced && certified low && certified v &&
        certified (f.h*low*v-square (f.Z*f.head u)))

noncomputable def relativeAt (d : Strip) (f : Frame) (i : I) :=
  let u := J.zVar i
  let a := line (square u) d.base d.gain
  let v := f.rhs u
  fitsHere d i && decide (d.cost = 0 ∧ d.extra = 0) &&
    decide (0 < f.h.range.lo) && f.forced && certified a && certified v &&
    certified (f.h*a*v-square (f.head u))

noncomputable def check (p : Probe) : Frame → I → Bool :=
  Probe.rec (motive := fun _ => Frame → I → Bool)
    distant
    (fun r n f i => near f (J.zVar i) r n)
    (fun r n t f i => gain f (J.zVar i) r n t)
    (fun r n k t f i => moving f (J.zVar i) r n k t)
    relativeAt rimCheck elementary
    (fun k _ recCheck => scaled k recCheck) p

theorem fits_eq (d : Strip) (i : I) : fitsHere d i = fits d i := by
  rw [fitsHere,valid_eq]
  rfl

theorem check_eq (p : Probe) : check p = p.check := by
  induction p with
  | far d mode =>
    funext f i
    change distant d mode f i = far f i d mode
    simp only [distant]
    rw [fits_eq]
    cases mode <;> rfl
  | relative d =>
    funext f i
    change relativeAt d f i = relative d f i
    simp only [relativeAt]
    rw [fits_eq]
    rfl
  | scaled k q ih =>
    change scaled k (check q) = _
    rw [ih]
    rfl
  | near | gain | moving | rim | elementary => rfl

theorem pass {p : Probe} {f : Frame} {i : I} (h : check p f i = true) :
    p.check f i = true := by rwa [check_eq] at h

end CQC.Cover.Vertical.Horizontal.Fast
#print axioms CQC.Cover.Vertical.Horizontal.Fast.fits_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.check_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.pass
