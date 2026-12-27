import CQC.BoundForms

/-! Evaluation on finite arrays. Storing the full residual matrix after
each elimination avoids expanding the same expression in every subsequent
entry. The equality below holds for arbitrary lists of pivots, including
lists rejected by the coverage check. -/
namespace CQC.Cover.Grid.Stored
open Elimination Finset

variable {n : ℕ} {α : Type}

-- A stored table is data. Its arguments are evaluated before a lookup
-- function is formed, including when the compiler expands partial applications.
@[noinline] def tabulate (f : Fin n → α) : Vector α n := Vector.ofFn f

theorem tabulate_eq (f : Fin n → α) (i : Fin n) :
    (tabulate f)[i.val] = f i := by
  simp [tabulate]

@[noinline] def store (f : Fin n → Fin n → α) : Vector (Vector α n) n :=
  tabulate fun i => tabulate (f i)

def read (a : Vector (Vector α n) n) (i j : Fin n) : α := a[i.val][j.val]

theorem store_eq (f : Fin n → Fin n → α) : read (store f) = f := by
  funext i j
  simp [read,store,tabulate]

def eliminate (M : Enclosure (Fin n)) : List (Pivot (Fin n)) → Bool
  | [] => true
  | p :: l => decide (0 < (M p.key p.key).lo) && eliminate (read (store (reduce M p))) l

theorem eliminate_eq (M : Enclosure (Fin n)) (l : List (Pivot (Fin n))) :
    eliminate M l = check M l := by
  induction l generalizing M with
  | nil => rfl
  | cons p l ih => rw [eliminate,store_eq,ih,check]

def test (P : Table (Fin n)) (s : Schedule (Fin n)) : Bool :=
  let A := read (store P)
  decide (∀ i j, j ≤ i → (A i j).poly.planar = true) &&
    decide (∀ k l, @indices (Fin n) (fun a b => LinearOrder.toDecidableEq a b) (s k l) = univ ∧
      eliminate (read (store (controls A k l))) (s k l) = true)

private theorem truth_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem test_eq (P : Table (Fin n)) (s : Schedule (Fin n)) :
    test P s = passes P s := by
  apply truth_eq
  simp only [test,passes,Bool.and_eq_true,decide_eq_true_eq,store_eq,eliminate_eq]

end CQC.Cover.Grid.Stored

/-! Projection to the integer part of a bound. The multiplication in
this structure uses exactly the zero and unit shortcuts in Bound. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Finset

structure Scalar where
  jet : J

instance : Zero Scalar := ⟨⟨0⟩⟩
instance : _root_.One Scalar := ⟨⟨J.integer 1⟩⟩
instance : Add Scalar := ⟨fun x y => ⟨x.jet+y.jet⟩⟩
instance : Neg Scalar := ⟨fun x => ⟨-x.jet⟩⟩
instance : Sub Scalar := ⟨fun x y => x + -y⟩
instance : Mul Scalar := ⟨fun x y => ⟨x.jet.times y.jet⟩⟩
instance : SMul Scalar Scalar := ⟨(· * ·)⟩

theorem same {x y : Scalar} (h : x.jet = y.jet) : x = y := by
  cases x
  cases y
  exact congrArg Scalar.mk h

instance : AddCommMonoid Scalar where
  zero := 0
  add := (· + ·)
  add_assoc x y z := same (add_assoc x.jet y.jet z.jet)
  add_zero x := same (add_zero x.jet)
  zero_add x := same (zero_add x.jet)
  add_comm x y := same (add_comm x.jet y.jet)
  nsmul := nsmulRec

def fraction (a b : ℤ) : Scalar := ⟨J.fraction a b⟩

variable {V : Zone} {ι κ γ : Type}

def pack (x : Bound V) : Scalar := ⟨x.jet⟩
def vec (x : ι → Bound V) := fun i => pack (x i)
def mat (x : ι → κ → Bound V) := fun i => vec (x i)

@[simp] theorem pack_zero : pack (0 : Bound V) = 0 := rfl
@[simp] theorem pack_one : pack (1 : Bound V) = 1 := rfl
@[simp] theorem pack_add (a b : Bound V) : pack (a+b) = pack a + pack b := rfl
@[simp] theorem pack_sub (a b : Bound V) : pack (a-b) = pack a - pack b := rfl
@[simp] theorem pack_neg (a : Bound V) : pack (-a) = -pack a := rfl
@[simp] theorem pack_mul (a b : Bound V) : pack (a*b) = pack a * pack b := rfl
@[simp] theorem pack_fraction (a b : ℤ) (h : 0 < b) :
    pack (Bound.fraction a b h : Bound V) = fraction a b := rfl

theorem pack_sum (s : Finset γ) (f : γ → Bound V) :
    pack (∑ i ∈ s, f i) = ∑ i ∈ s, pack (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,pack_add,ih]

@[simp] theorem vec_add (a b : ι → Bound V) : vec (a+b) = vec a + vec b := rfl
@[simp] theorem vec_sub (a b : ι → Bound V) : vec (a-b) = vec a - vec b := rfl
@[simp] theorem vec_scale (c : Bound V) (a : ι → Bound V) :
    vec (c • a) = pack c • vec a := rfl
@[simp] theorem mat_add (a b : ι → κ → Bound V) : mat (a+b) = mat a + mat b := rfl
@[simp] theorem mat_sub (a b : ι → κ → Bound V) : mat (a-b) = mat a - mat b := rfl
@[simp] theorem mat_scale (c : Bound V) (a : ι → κ → Bound V) :
    mat (c • a) = pack c • mat a := rfl

@[simp] theorem vec_sum (s : Finset γ) (f : γ → ι → Bound V) :
    vec (∑ i ∈ s, f i) = ∑ i ∈ s, vec (f i) := by
  funext j
  simp only [vec,Finset.sum_apply,pack_sum]

@[simp] theorem mat_sum (s : Finset γ) (f : γ → ι → κ → Bound V) :
    mat (∑ i ∈ s, f i) = ∑ i ∈ s, mat (f i) := by
  funext j k
  simp only [mat,vec,Finset.sum_apply,pack_sum]

end CQC.Cover.Boxes.Output
