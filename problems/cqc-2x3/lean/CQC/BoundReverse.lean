import CQC.BoundCosts
import CQC.UnitElim

/-! Reverse form and reverse row, shared by the unrestricted
and one-order trials. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial
variable {V : Zone}

def backForm (m : Moments V) (x μ ν P Y U : Bound V) :=
  initial (flip (standard V)) m m.h μ (x*ν) P Y U x 1

def backRow (m : Moments V) (x z b μ ν dx ex W : Bound V) :=
  direction (flip (standard V)) m m.h μ (x*ν) (z*(b+m.h*W)) b z 1 dx ex x

variable (t : V.Domain)

@[simp] theorem backForm_at (m : Moments V) (x μ ν P Y U : Bound V) :
    mat t (backForm m x μ ν P Y U) =
    Raw.backForm (atData t m) (x.real t) (μ.real t) (ν.real t) (P.real t) (Y.real t) (U.real t) := by
  rw [backForm,initial_at,flip_at,standard_at,Bound.real_mul,Bound.real_one]
  rfl

theorem backRow_at (m : Moments V) (x z b μ ν dx ex W : Bound V)
    (hd : dx.real t = d (x.real t)) (he : ex.real t = e (x.real t))
    (hw : W.real t = Vertical.W (z.real t^2) (x.real t^2)) :
    vec t (backRow m x z b μ ν dx ex W) =
    Raw.backRow (atData t m) (x.real t) (z.real t) (b.real t) (μ.real t) (ν.real t) := by
  simp only [backRow,direction_at,flip_at,standard_at,Bound.real_mul,Bound.real_add,
    Bound.real_one,hd,he,hw]
  rfl

@[simp] theorem single_at (a : Line V) : mat t ![a] = ![vec t a] := by
  funext i
  fin_cases i
  rfl

@[simp] theorem one_at (a : Bound V) : vec t ![a] = ![a.real t] := by
  funext i
  fin_cases i
  rfl

end CQC.Cover.Boxes.Enclose
