import CQC.BoundForms

/-! Read an unnormalized moment block directly from a parameter
array. Evaluation on the common domain commutes with the reader. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid CQC.Cover.MomentBlock Recorded

abbrev ArrayAt (V : Zone) := ℕ → Bound V
abbrev Moments (V : Zone) := Data (Bound V)
variable {V : Zone}

def atData (t : V.Domain) (m : Moments V) : Data ℝ :=
  m.map (fun d => d.real t)

def sym (a b c d e f : Bound V) : Core V :=
  ![![a,b,c],![b,d,e],![c,e,f]]

def read (p : ArrayAt V) (h : Bound V) (i : ℕ) (odd : Core V) : Moments V where
  h := h
  j := ![p i,p (i+1),p (i+2)]
  l := ![p (i+3),p (i+4),p (i+5)]
  U := sym (p (i+6)) (p (i+7)) (p (i+8)) (p (i+9)) (p (i+10)) (p (i+11))
  V := odd

def bRead (p : ArrayAt V) (h : Bound V) (i : ℕ) :=
  read p h i (sym (p (i+12)) (p (i+13)) (p (i+14)) (p (i+15)) (p (i+16)) 0)

def tRead (p : ArrayAt V) :=
  read p 1 4 (sym (p 16) (p 17) (p 18) 0 0 0)

def fRead (p : ArrayAt V) (D : Block V) :=
  read p (p 0) 8 (sym (p 20) (p 21)
    (D 1 5*Bound.fraction 100 79 - p 10*Bound.fraction 1 3) (p 22) 0 0)

def sRead (p : ArrayAt V) :=
  read p (Bound.fraction 2 1-p 0) 23 (sym (p 35) (p 36) (p 37) (p 38) 0 0)

variable (t : V.Domain)

@[simp] theorem sym_at (a b c d e f : Bound V) :
    mat t (sym a b c d e f) =
    sym3 (a.real t) (b.real t) (c.real t) (d.real t) (e.real t) (f.real t) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem triple_at (a b c : Bound V) :
    vec t ![a,b,c] = ![a.real t,b.real t,c.real t] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pair_at {ι : Type} (a b : ι → Bound V) :
    mat t ![a,b] = ![vec t a,vec t b] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem two_at (a b : Bound V) :
    vec t ![a,b] = ![a.real t,b.real t] := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem row_at {ι : Type} (A : ι → Line V) (i : ι) :
    vec t (A i) = mat t A i := rfl

theorem read_at (p : ArrayAt V) (h : Bound V) (i : ℕ) (odd : Core V) :
    atData t (read p h i odd) = columns (vec t p) (h.real t) i (mat t odd) := by
  change Data.mk (h.real t) (vec t ![p i,p (i+1),p (i+2)])
    (vec t ![p (i+3),p (i+4),p (i+5)])
    (mat t (sym (p (i+6)) (p (i+7)) (p (i+8)) (p (i+9)) (p (i+10)) (p (i+11))))
    (mat t odd) = _
  rw [triple_at,triple_at,sym_at]
  rfl

@[simp] theorem bRead_at (p : ArrayAt V) (h : Bound V) (i : ℕ) :
    atData t (bRead p h i) = boundedMoment (vec t p) (h.real t) i := by
  rw [bRead,read_at,sym_at,Bound.real_zero]
  rfl

@[simp] theorem tRead_at (p : ArrayAt V) :
    atData t (tRead p) = tailMoment (vec t p) := by
  rw [tRead,read_at,sym_at,Bound.real_zero,Bound.real_one]
  rfl

theorem fRead_at (p : ArrayAt V) (D : Block V) (m : Atom) (hd : mat t D = m.D) :
    atData t (fRead p D) = firstMoment (vec t p) m := by
  rw [fRead,read_at,sym_at,Bound.real_zero,Bound.real_sub,Bound.real_mul,Bound.real_mul,
    Bound.real_fraction,Bound.real_fraction]
  have he : (D 1 5).real t = m.D 1 5 := by rw [← hd]; rfl
  rw [he]
  have hf : m.D 1 5*(↑(100:ℤ) / ↑(79:ℤ) : ℝ) - (p 10).real t*(↑(1:ℤ) / ↑(3:ℤ) : ℝ) =
      m.D 1 5 / Vertical.c - (p 10).real t/3 := by
    unfold Vertical.c
    push_cast
    ring
  rw [hf]
  rfl

@[simp] theorem sRead_at (p : ArrayAt V) :
    atData t (sRead p) = secondMoment (vec t p) := by
  rw [sRead,read_at,sym_at,Bound.real_zero,Bound.real_sub,Bound.real_fraction]
  simp only [Int.cast_ofNat,Int.cast_one,div_one]
  rfl

end CQC.Cover.Boxes.Enclose
