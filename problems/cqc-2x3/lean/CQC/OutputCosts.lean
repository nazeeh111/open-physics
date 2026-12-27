import CQC.OutputForms
import CQC.BoundCosts
import CQC.BoundFront

/-! Integer projection of the two rows and their quadratic costs. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Recorded TestMatrix

variable {V : Zone}

def two : Scalar := fraction 2 1

def third (a : Scalar) := a*fraction 1 3

def half (a : Scalar) := a*fraction 1 2

def c : Scalar := fraction 79 100

def sq (a : Scalar) : Scalar := a*a

def initial (L : Frame) (m : Moments) (h μ ν P Y U v a : Scalar) :=
  h • square (L 1) -
  (two : Scalar) • (μ • square (L 1) + ν • cross (L 1) (L 3)) +
  (P • square (L 0) + Y • cross (L 0) (L 2) + U • square (L 2)) -
  (c : Scalar) • (form L m.U + (v • form L m.V + third (two*a) • cross (L 0) (vector L m.j)))

def direction (L : Frame) (m : Moments) (h μ ν p q s z d e r : Scalar) :=
  h • L 1 - (μ • L 1 + ν • L 3) - (p • L 0 + q • L 2) +
  (c*s) • ((-z*d*m.h) • L 0 + d • vector L m.j + e • vector L m.l) +
  (half c : Scalar) • (r • product L m.V + (third two : Scalar) • firstRow L m.j)

def reserve : Block := square (standard 0) + square (standard 1)

def band (L : Frame) (x : Scalar) :=
  (1-sq x) • square (L 0) - (two*x) • cross (L 0) (L 2) - square (L 2)

def charge (x z : Scalar) := fraction 9 4*sq (1+x)*sq (1+z)

def spend (L : Frame) (x z : Scalar) :=
  square (L 4) + charge x z • square (L 0)

def recover (L : Frame) (x z : Scalar) :=
  charge x z • square (L 0) + square (x • L 4 + L 5)

def expense (L : Frame) (z β ξ τ : Scalar) :=
  (fraction 3 2*ξ) • square (L 1) - β • square (L 4) - τ • band (flip L) z

def refund (L : Frame) (z β ξ : Scalar) :=
  β • square (z • L 4 + L 6) - (fraction 3 2*ξ) • square (L 1)

def upper (a f g : Scalar) :=
  a • standard 0 + f • standard 1 + g • standard 4

def shifted (a f g : Scalar) :=
  upper a f g + (a • standard 2 + f • standard 4 + g • standard 5)

def trace (x : Scalar) := 1+third (two*x)+sq x

def budget (x z h θ β : Scalar) :=
  third (two*h) - θ*trace x - fraction 3 2*β*sq ((1+x)*(1+z))

def weight (x z θ β ξ : Scalar) :=
  (θ*trace x+fraction 3 2*β*sq ((1+x)*(1+z))+sq x*ξ)*fraction 3 2

def backForm (m : Moments) (x μ ν P Y U : Scalar) :=
  initial (flip (standard)) m m.h μ (x*ν) P Y U x 1

def backRow (m : Moments) (x z b μ ν dx ex W : Scalar) :=
  direction (flip (standard)) m m.h μ (x*ν) (z*(b+m.h*W)) b z 1 dx ex x

def switchValue (p : ArrayAt) (D : Block) :=
  half ((p 20 + third (two*p 8))*c) - D 1 2

def frontForm (p : ArrayAt) (D : Block) (x z : Scalar) :=
  initial (standard) (fRead p D) 0 (p 39) (p 40) (p 41) (x*(c*p 38)) 0 z z

def frontRow (p : ArrayAt) (D : Block) (z dz ez W : Scalar) :=
  let q := switchValue p D
  direction (standard) (fRead p D) 0 (p 39) (p 40) (q+p 0*z*W) q 1 z dz ez 1

@[simp] theorem initial_eq (L : Enclose.Frame V) (m : Enclose.Moments V)
    (h μ ν P Y U v a : Bound V) :
    mat (Enclose.initial L m h μ ν P Y U v a) =
      initial (mat L) (moments m) (pack h) (pack μ) (pack ν) (pack P) (pack Y)
        (pack U) (pack v) (pack a) := by
  simp only [Enclose.initial,mat_sub,mat_add,mat_scale,square_eq,cross_eq,form_eq,vector_eq]
  rfl

@[simp] theorem direction_eq (L : Enclose.Frame V) (m : Enclose.Moments V)
    (h μ ν p q s z d e r : Bound V) :
    vec (Enclose.direction L m h μ ν p q s z d e r) =
      direction (mat L) (moments m) (pack h) (pack μ) (pack ν) (pack p) (pack q)
        (pack s) (pack z) (pack d) (pack e) (pack r) := by
  simp only [Enclose.direction,vec_sub,vec_add,vec_scale,vector_eq,product_eq,firstRow_eq]
  rfl

@[simp] theorem reserve_eq : mat (Enclose.reserve V) = reserve := by
  simp only [Enclose.reserve,mat_add,square_eq,standard_row]
  rfl

@[simp] theorem band_eq (L : Enclose.Frame V) (x : Bound V) :
    mat (Enclose.band L x) = band (mat L) (pack x) := by
  simp only [Enclose.band,mat_sub,mat_scale,square_eq,cross_eq]
  rfl

@[simp] theorem spend_eq (L : Enclose.Frame V) (x z : Bound V) :
    mat (Enclose.spend L x z) = spend (mat L) (pack x) (pack z) := rfl

@[simp] theorem recover_eq (L : Enclose.Frame V) (x z : Bound V) :
    mat (Enclose.recover L x z) = recover (mat L) (pack x) (pack z) := rfl

@[simp] theorem expense_eq (L : Enclose.Frame V) (z β ξ τ : Bound V) :
    mat (Enclose.expense L z β ξ τ) =
      expense (mat L) (pack z) (pack β) (pack ξ) (pack τ) := rfl

@[simp] theorem refund_eq (L : Enclose.Frame V) (z β ξ : Bound V) :
    mat (Enclose.refund L z β ξ) = refund (mat L) (pack z) (pack β) (pack ξ) := rfl

@[simp] theorem upper_eq (a f g : Bound V) :
    vec (Enclose.upper a f g) = upper (pack a) (pack f) (pack g) := by
  simp only [Enclose.upper,vec_add,vec_scale,standard_row]
  rfl

@[simp] theorem shifted_eq (a f g : Bound V) :
    vec (Enclose.shifted a f g) = shifted (pack a) (pack f) (pack g) := by
  simp only [Enclose.shifted,vec_add,vec_scale,upper_eq,standard_row]
  rfl

@[simp] theorem backForm_eq (m : Enclose.Moments V) (x μ ν P Y U : Bound V) :
    mat (Enclose.backForm m x μ ν P Y U) =
      backForm (moments m) (pack x) (pack μ) (pack ν) (pack P) (pack Y) (pack U) := by
  rw [Enclose.backForm,initial_eq,flip_eq,standard_eq]
  rfl

@[simp] theorem backRow_eq (m : Enclose.Moments V) (x z b μ ν dx ex W : Bound V) :
    vec (Enclose.backRow m x z b μ ν dx ex W) = backRow (moments m) (pack x) (pack z)
      (pack b) (pack μ) (pack ν) (pack dx) (pack ex) (pack W) := by
  rw [Enclose.backRow,direction_eq,flip_eq,standard_eq]
  rfl

@[simp] theorem frontForm_eq (p : Enclose.ArrayAt V) (D : Enclose.Block V) (x z : Bound V) :
    mat (Enclose.frontForm p D x z) = frontForm (vec p) (mat D) (pack x) (pack z) := by
  rw [Enclose.frontForm,initial_eq,standard_eq,fRead_eq]
  rfl

@[simp] theorem frontRow_eq (p : Enclose.ArrayAt V) (D : Enclose.Block V) (z dz ez W : Bound V) :
    vec (Enclose.frontRow p D z dz ez W) =
      frontRow (vec p) (mat D) (pack z) (pack dz) (pack ez) (pack W) := by
  simp only [Enclose.frontRow,direction_eq,standard_eq,fRead_eq]
  rfl

end CQC.Cover.Boxes.Output
