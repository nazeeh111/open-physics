import CQC.JetCarrier
import CQC.MatrixEntry

/-! Enclosures in the seven-feature coordinates. Every identity
in this file is pointwise over a common parameter domain. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Finset

abbrev Line (V : Zone) := Fin 7 → Bound V
abbrev Block (V : Zone) := Fin 7 → Line V
abbrev Frame (V : Zone) := Fin 7 → Line V
abbrev Col (V : Zone) := Fin 3 → Bound V
abbrev Core (V : Zone) := Fin 3 → Col V

variable {V : Zone}

instance : SMul (Bound V) (Bound V) := ⟨(· * ·)⟩

def vec {ι : Type} (t : V.Domain) (v : ι → Bound V) : ι → ℝ :=
  fun i => (v i).real t

def mat {ι κ : Type} (t : V.Domain) (A : ι → κ → Bound V) :=
  fun i => vec t (A i)

section Evaluation
variable {ι κ γ : Type} (t : V.Domain)

@[simp] theorem vec_add (a b : ι → Bound V) :
    vec t (a+b) = vec t a + vec t b := rfl

@[simp] theorem vec_sub (a b : ι → Bound V) :
    vec t (a-b) = vec t a - vec t b := rfl

@[simp] theorem vec_scale (c : Bound V) (a : ι → Bound V) :
    vec t (c • a) = c.real t • vec t a := rfl

@[simp] theorem mat_add (a b : ι → κ → Bound V) :
    mat t (a+b) = mat t a + mat t b := rfl

@[simp] theorem mat_sub (a b : ι → κ → Bound V) :
    mat t (a-b) = mat t a - mat t b := rfl

@[simp] theorem mat_scale (c : Bound V) (a : ι → κ → Bound V) :
    mat t (c • a) = c.real t • mat t a := rfl

@[simp] theorem vec_sum (s : Finset γ) (f : γ → ι → Bound V) :
    vec t (∑ i ∈ s, f i) = ∑ i ∈ s, vec t (f i) := by
  funext j
  simp only [vec,Finset.sum_apply,Bound.real_sum]

@[simp] theorem mat_sum (s : Finset γ) (f : γ → ι → κ → Bound V) :
    mat t (∑ i ∈ s, f i) = ∑ i ∈ s, mat t (f i) := by
  funext j k
  simp only [mat,vec,Finset.sum_apply,Bound.real_sum]

end Evaluation

def standard (V : Zone) : Frame V := fun i j => if i = j then 1 else 0
def flip (L : Frame V) : Frame V := fun i => L (exchange i)
def square (a : Line V) : Block V := fun i j => a i*a j
def cross (a b : Line V) : Block V :=
  fun i j => Bound.fraction 1 2 * (a i*b j + b i*a j)
def vector (L : Frame V) (p : Col V) : Line V :=
  ∑ i, p i • L (Layout.pick i)
def form (L : Frame V) (p : Core V) : Block V :=
  ∑ i, ∑ j, p i j • cross (L (Layout.pick i)) (L (Layout.pick j))
def product (L : Frame V) (p : Core V) : Line V :=
  ∑ i, ∑ j, p i j • L (Layout.cell i j)
def firstRow (L : Frame V) (j : Col V) : Line V :=
  ∑ i, j i • L (Layout.cell 0 i)

variable (t : V.Domain)

@[simp] theorem standard_at : mat t (standard V) = coord := by
  funext i j
  simp only [mat,vec,standard,Bound.real_if,Bound.real_zero,Bound.real_one,coord]

@[simp] theorem flip_at (L : Frame V) : mat t (flip L) = Layout.flip (mat t L) := rfl

@[simp] theorem square_at (a : Line V) :
    mat t (square a) = squareForm (vec t a) := rfl

@[simp] theorem cross_at (a b : Line V) :
    mat t (cross a b) = crossForm (vec t a) (vec t b) := by
  funext i j
  simp only [mat,vec,cross,crossForm,dyad,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Bound.real_mul,Bound.real_add,Bound.real_fraction,Int.cast_one,Int.cast_ofNat]

@[simp] theorem vector_at (L : Frame V) (p : Col V) :
    vec t (vector L p) = Layout.liftRow (mat t L) (vec t p) := by
  rw [vector,vec_sum]
  rfl

@[simp] theorem form_at (L : Frame V) (p : Core V) :
    mat t (form L p) = Layout.liftForm (mat t L) (mat t p) := by
  simp only [form,mat_sum,mat_scale,cross_at]
  rfl

@[simp] theorem product_at (L : Frame V) (p : Core V) :
    vec t (product L p) = Layout.prodRow (mat t L) (mat t p) := by
  rw [product,vec_sum]
  simp only [vec_sum]
  rfl

@[simp] theorem first_at (L : Frame V) (j : Col V) :
    vec t (firstRow L j) = Layout.firstRow (mat t L) (vec t j) := by
  rw [firstRow,vec_sum]
  rfl

end CQC.Cover.Boxes.Enclose
