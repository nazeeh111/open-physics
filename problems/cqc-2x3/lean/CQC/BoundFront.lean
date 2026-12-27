import CQC.BoundReverse

/-! Forward trial with a free first observable. The cross
coefficient is determined by the same entry of the unrestricted
atom as in the exact zero-row argument. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial
variable {V : Zone}

def switchValue (p : ArrayAt V) (D : Block V) :=
  half ((p 20 + third (two*p 8))*c) - D 1 2

def frontForm (p : ArrayAt V) (D : Block V) (x z : Bound V) :=
  initial (standard V) (fRead p D) 0 (p 39) (p 40) (p 41) (x*(c*p 38)) 0 z z

def frontRow (p : ArrayAt V) (D : Block V) (z dz ez W : Bound V) :=
  let q := switchValue p D
  direction (standard V) (fRead p D) 0 (p 39) (p 40) (q+p 0*z*W) q 1 z dz ez 1

variable (t : V.Domain)

theorem switchValue_at (p : ArrayAt V) (D : Block V) (m : Atom) (hd : mat t D = m.D) :
    (switchValue p D).real t = Raw.front (vec t p) m := by
  have he : (D 1 2).real t = m.D 1 2 := by rw [← hd]; rfl
  simp only [switchValue,Bound.real_sub,half_at,Bound.real_mul,Bound.real_add,third_at,
    two_at_real,c_at,he]
  rfl

theorem frontForm_at (p : ArrayAt V) (D : Block V) (x z : Bound V)
    (m : Atom) (hd : mat t D = m.D) :
    mat t (frontForm p D x z) = Raw.frontForm (vec t p) m (x.real t) (z.real t) := by
  simp only [frontForm,initial_at,standard_at,fRead_at t p D m hd,Bound.real_zero,
    Bound.real_mul,c_at]
  rfl

theorem frontRow_at (p : ArrayAt V) (D : Block V) (x z dz ez W : Bound V)
    (m : Atom) (hd : mat t D = m.D) (hdz : dz.real t = d (z.real t))
    (hez : ez.real t = e (z.real t))
    (hw : W.real t = Vertical.W (x.real t^2) (z.real t^2)) :
    vec t (frontRow p D z dz ez W) = Raw.frontRow (vec t p) m (x.real t) (z.real t) := by
  simp only [frontRow,direction_at,standard_at,fRead_at t p D m hd,switchValue_at t p D m hd,
    Bound.real_one,Bound.real_zero,Bound.real_mul,Bound.real_add,hdz,hez,hw]
  rfl

end CQC.Cover.Boxes.Enclose
