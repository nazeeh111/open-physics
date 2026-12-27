import CQC.MatrixCache
import CQC.BoundColumns

/-! Removing the real-valued fields commutes with the finite sums,
the seven-feature calculations and the readers for each moment block. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Recorded TestMatrix

variable {V : Zone}

abbrev Line := Fin 7 → Scalar
abbrev Block := Fin 7 → Line
abbrev Frame := Fin 7 → Line
abbrev Col := Fin 3 → Scalar
abbrev Core := Fin 3 → Col
abbrev ArrayAt := ℕ → Scalar
abbrev Moments := MomentBlock.Data Scalar

def moments (m : Enclose.Moments V) : Moments := m.map pack

def standard : Frame := fun i j => if i = j then 1 else 0

def flip (L : Frame) : Frame := fun i => L (exchange i)

def square (a : Line) : Block := fun i j => a i*a j

def cross (a b : Line) : Block :=
  fun i j => fraction 1 2 * (a i*b j + b i*a j)

def vector (L : Frame) (p : Col) : Line :=
  ∑ i, p i • L (Layout.pick i)

def form (L : Frame) (p : Core) : Block :=
  ∑ i, ∑ j, p i j • cross (L (Layout.pick i)) (L (Layout.pick j))

def product (L : Frame) (p : Core) : Line :=
  ∑ i, ∑ j, p i j • L (Layout.cell i j)

def firstRow (L : Frame) (j : Col) : Line :=
  ∑ i, j i • L (Layout.cell 0 i)

def sym (a b c d e f : Scalar) : Core :=
  ![![a,b,c],![b,d,e],![c,e,f]]

def read (p : ArrayAt) (h : Scalar) (i : ℕ) (odd : Core) : Moments where
  h := h
  j := ![p i,p (i+1),p (i+2)]
  l := ![p (i+3),p (i+4),p (i+5)]
  U := sym (p (i+6)) (p (i+7)) (p (i+8)) (p (i+9)) (p (i+10)) (p (i+11))
  V := odd

def bRead (p : ArrayAt) (h : Scalar) (i : ℕ) :=
  read p h i (sym (p (i+12)) (p (i+13)) (p (i+14)) (p (i+15)) (p (i+16)) 0)

def tRead (p : ArrayAt) :=
  read p 1 4 (sym (p 16) (p 17) (p 18) 0 0 0)

def fRead (p : ArrayAt) (D : Block) :=
  read p (p 0) 8 (sym (p 20) (p 21)
    (D 1 5*fraction 100 79 - p 10*fraction 1 3) (p 22) 0 0)

def sRead (p : ArrayAt) :=
  read p (fraction 2 1-p 0) 23 (sym (p 35) (p 36) (p 37) (p 38) 0 0)

@[simp] theorem standard_eq : mat (Enclose.standard V) = standard := by
  funext i j
  unfold mat vec Enclose.standard standard
  split <;> rfl

@[simp] theorem flip_eq (L : Enclose.Frame V) :
    mat (Enclose.flip L) = flip (mat L) := rfl

@[simp] theorem square_eq (a : Enclose.Line V) :
    mat (Enclose.square a) = square (vec a) := rfl

@[simp] theorem cross_eq (a b : Enclose.Line V) :
    mat (Enclose.cross a b) = cross (vec a) (vec b) := rfl

@[simp] theorem vector_eq (L : Enclose.Frame V) (p : Enclose.Col V) :
    vec (Enclose.vector L p) = vector (mat L) (vec p) := by
  rw [Enclose.vector,vec_sum]
  rfl

@[simp] theorem form_eq (L : Enclose.Frame V) (p : Enclose.Core V) :
    mat (Enclose.form L p) = form (mat L) (mat p) := by
  simp only [Enclose.form,mat_sum,mat_scale,cross_eq]
  rfl

@[simp] theorem product_eq (L : Enclose.Frame V) (p : Enclose.Core V) :
    vec (Enclose.product L p) = product (mat L) (mat p) := by
  simp only [Enclose.product,vec_sum]
  rfl

@[simp] theorem firstRow_eq (L : Enclose.Frame V) (j : Enclose.Col V) :
    vec (Enclose.firstRow L j) = firstRow (mat L) (vec j) := by
  rw [Enclose.firstRow,vec_sum]
  rfl

@[simp] theorem sym_eq (a b c d e f : Bound V) :
    mat (Enclose.sym a b c d e f) = sym (pack a) (pack b) (pack c) (pack d) (pack e) (pack f) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem triple_eq (a b c : Bound V) :
    vec ![a,b,c] = ![pack a,pack b,pack c] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pair_eq {ι : Type} (a b : ι → Bound V) :
    mat ![a,b] = ![vec a,vec b] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem two_eq (a b : Bound V) :
    vec ![a,b] = ![pack a,pack b] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem standard_row (i : Fin 7) :
    vec (Enclose.standard V i) = standard i :=
  congrFun (standard_eq (V := V)) i

theorem read_eq (p : Enclose.ArrayAt V) (h : Bound V) (i : ℕ) (odd : Enclose.Core V) :
    moments (Enclose.read p h i odd) = read (vec p) (pack h) i (mat odd) := by
  change MomentBlock.Data.mk (pack h) (vec ![p i,p (i+1),p (i+2)])
    (vec ![p (i+3),p (i+4),p (i+5)])
    (mat (Enclose.sym (p (i+6)) (p (i+7)) (p (i+8)) (p (i+9)) (p (i+10)) (p (i+11))))
    (mat odd) = _
  rw [triple_eq,triple_eq,sym_eq]
  rfl

@[simp] theorem bRead_eq (p : Enclose.ArrayAt V) (h : Bound V) (i : ℕ) :
    moments (Enclose.bRead p h i) = bRead (vec p) (pack h) i := by
  rw [Enclose.bRead,read_eq,sym_eq]
  rfl

@[simp] theorem tRead_eq (p : Enclose.ArrayAt V) :
    moments (Enclose.tRead p) = tRead (vec p) := by
  rw [Enclose.tRead,read_eq,sym_eq]
  rfl

@[simp] theorem fRead_eq (p : Enclose.ArrayAt V) (D : Enclose.Block V) :
    moments (Enclose.fRead p D) = fRead (vec p) (mat D) := by
  rw [Enclose.fRead,read_eq,sym_eq]
  rfl

@[simp] theorem sRead_eq (p : Enclose.ArrayAt V) :
    moments (Enclose.sRead p) = sRead (vec p) := by
  rw [Enclose.sRead,read_eq,sym_eq]
  rfl

end CQC.Cover.Boxes.Output
