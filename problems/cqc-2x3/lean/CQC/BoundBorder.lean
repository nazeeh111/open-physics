import CQC.BoundForms

/-! Border extension and selection of coordinates commute with
pointwise evaluation. This is used for both matrix tests on each
type of rectangle. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid CQC.Cover.Elimination TestMatrix

variable {V : Zone} {ι κ : Type}
abbrev Band (V : Zone) (ι : Type) := ι → ι → Bound V

def average (A : Band V ι) : Band V ι :=
  fun i j => (A i j + A j i)*Bound.fraction 1 2

def extend [DecidableEq κ] (A : Band V ι) (m : κ → ι → Bound V) (h : κ → Bound V) :
    Band V (ι ⊕ κ)
  | .inl i, .inl j => A i j
  | .inl i, .inr j => m j i
  | .inr i, .inl j => m i j
  | .inr i, .inr j => if i = j then h i else 0

def select (s : Selection ι κ) (d : κ → Bound V) (A : Band V ι) : Band V κ :=
  fun i j => (d i*d j)*A (s.back i) (s.back j)

def fixed (s : Selection ι κ) (A : Band V ι) : Band V κ :=
  fun i j => A (s.back i) (s.back j)

def pivot (A : Block V) (k : Line V) (p : Bound V) : Band V WithPivot :=
  extend A (fun _ => k) (fun _ => p)

def extra {n : ℕ} (m : Fin n → Line V) (i : Fin n) : WithPivot → Bound V :=
  Sum.elim (m i) (fun _ => 0)

def ok [LinearOrder ι] [Fintype ι] (M : Band V ι) (s : Schedule ι) :=
  passes (Bound.table M) s

variable (t : V.Domain)

@[simp] theorem average_at (A : Band V ι) : mat t (average A) = TestMatrix.sym (mat t A) := by
  funext i j
  simp only [mat,vec,average,TestMatrix.sym,Bound.real_mul,Bound.real_fraction,Bound.real_add]
  push_cast
  ring

@[simp] theorem extend_at [DecidableEq κ] (A : Band V ι) (m : κ → ι → Bound V)
    (h : κ → Bound V) :
    mat t (extend A m h) = expand (mat t A) (mat t m) (vec t h) := by
  funext i j
  cases i <;> cases j <;> simp only [mat,vec,extend,expand,Bound.real_if,Bound.real_zero]

@[simp] theorem select_at (s : Selection ι κ) (d : κ → Bound V) (A : Band V ι) :
    mat t (select s d A) = compress s (vec t d) (mat t A) := rfl

@[simp] theorem fixed_at (s : Selection ι κ) (A : Band V ι) :
    mat t (fixed s A) = compress s (fun _ => 1) (mat t A) := by
  funext i j
  simp only [mat,vec,fixed,compress,one_mul]

@[simp] theorem pivot_at (A : Block V) (k : Line V) (p : Bound V) :
    mat t (pivot A k p) =
    expand (mat t A) (fun _ : Unit => vec t k) (fun _ => p.real t) := by
  rw [pivot,extend_at]
  rfl

theorem extra_at {n : ℕ} (m : Fin n → Line V) :
    mat t (extra m) = fun i => Sum.elim (mat t m i) (fun _ : Unit => (0:ℝ)) := by
  funext i j
  cases j <;> rfl

theorem positive_at [LinearOrder ι] [Fintype ι] {M : Band V ι} {s : Schedule ι}
    (h : ok M s = true) {A : Form ι} (ha : Elimination.Symmetric A)
    (e : mat t M = A) : TestMatrix.positive A := by
  apply Bound.certify M h t A ha
  intro i j
  rw [← e]
  rfl

end CQC.Cover.Boxes.Enclose
