import CQC.OutputForms
import CQC.BoundPivot

/-! Compression, bordering and finite elimination on an integer table. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Recorded TestMatrix

variable {V : Zone}

variable {ι κ : Type}
abbrev Band (ι : Type) := ι → ι → Scalar

structure Plain (n : ℕ) where
  A : Block
  B : Block
  m : Fin n → Line
  h : Fin n → Scalar

def plain {n : ℕ} (q : Enclose.Plain V n) : Plain n :=
  ⟨mat q.A,mat q.B,mat q.m,vec q.h⟩

structure Pivoted extends Plain 2 where
  k : Line
  p : Scalar
  numerator : Scalar

def pivoted (q : Enclose.Pivoted V) : Pivoted :=
  ⟨plain q.toPlain,vec q.k,pack q.p,pack q.numerator⟩

def ok {n : ℕ} (M : Band (Fin n)) (s : Schedule (Fin n)) :=
  Stored.test (fun i j => (M i j).jet) s

def average (A : Band ι) : Band ι :=
  fun i j => (A i j + A j i)*fraction 1 2

def extend [DecidableEq κ] (A : Band ι) (m : κ → ι → Scalar) (h : κ → Scalar) :
    Band (ι ⊕ κ)
  | .inl i, .inl j => A i j
  | .inl i, .inr j => m j i
  | .inr i, .inl j => m i j
  | .inr i, .inr j => if i = j then h i else 0

def select (s : Selection ι κ) (d : κ → Scalar) (A : Band ι) : Band κ :=
  fun i j => (d i*d j)*A (s.back i) (s.back j)

def fixed (s : Selection ι κ) (A : Band ι) : Band κ :=
  fun i j => A (s.back i) (s.back j)

def pivot (A : Block) (k : Line) (p : Scalar) : Band WithPivot :=
  extend A (fun _ => k) (fun _ => p)

def extra {n : ℕ} (m : Fin n → Line) (i : Fin n) : WithPivot → Scalar :=
  Sum.elim (m i) (fun _ => 0)

def leftB (q : Plain 2) := fixed bs (average q.A)

def rightB (q : Plain 2) := fixed bl (extend (average q.B) q.m q.h)

def leftT (q : Plain 1) := fixed ts (average q.A)

def rightT (q : Plain 1) := fixed tl (extend (average q.B) q.m q.h)

def testB (q : Plain 2) (s : Enclose.Order 5) (l : Enclose.Order 9) :=
  ok (leftB q) s && ok (rightB q) l

def testT (q : Plain 1) (s : Enclose.Order 4) (l : Enclose.Order 6) :=
  ok (leftT q) s && ok (rightT q) l

def diagonalAt (x : Scalar) (i : Fin 5) := if i = 1 then x else 1

def offset (a : Scalar) (i j : Fin 5) :=
  if i = 1 ∧ j = 1 then fraction 3 2*a else 0

def leftU (q : Pivoted) (x : Scalar) :=
  select us (diagonalAt x) (pivot (average q.A) q.k q.p) + offset q.numerator

def rightU (q : Pivoted) :=
  fixed ul (extend (pivot (average q.B) q.k q.p) (extra q.m) q.h)

def testU (q : Pivoted) (x : Scalar) (s : Enclose.Order 5) (l : Enclose.Order 8) :=
  ok (leftU q x) s && ok (rightU q) l

theorem average_eq (A : Enclose.Band V ι) :
    mat (Enclose.average A) = average (mat A) := rfl

theorem extend_eq [DecidableEq κ] (A : Enclose.Band V ι)
    (m : κ → ι → Bound V) (h : κ → Bound V) :
    mat (Enclose.extend A m h) = extend (mat A) (mat m) (vec h) := by
  funext i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  case inr.inr i j =>
    simp only [mat,vec,Enclose.extend,extend]
    split <;> rfl

theorem select_eq (s : Selection ι κ) (d : κ → Bound V) (A : Enclose.Band V ι) :
    mat (Enclose.select s d A) = select s (vec d) (mat A) := rfl

theorem fixed_eq (s : Selection ι κ) (A : Enclose.Band V ι) :
    mat (Enclose.fixed s A) = fixed s (mat A) := rfl

theorem pivot_eq (A : Enclose.Block V) (k : Enclose.Line V) (p : Bound V) :
    mat (Enclose.pivot A k p) = pivot (mat A) (vec k) (pack p) := by
  rw [Enclose.pivot,extend_eq]
  rfl

theorem extra_eq {n : ℕ} (m : Fin n → Enclose.Line V) :
    mat (Enclose.extra m) = extra (mat m) := by
  funext i j
  cases j <;> rfl

theorem diagonalAt_eq (x : Bound V) :
    vec (Enclose.diagonalAt x) = diagonalAt (pack x) := by
  funext i
  unfold vec Enclose.diagonalAt diagonalAt
  split <;> rfl

theorem offset_eq (a : Bound V) :
    mat (Enclose.offset a) = offset (pack a) := by
  funext i j
  unfold mat vec Enclose.offset offset
  split <;> rfl

theorem ok_eq {n : ℕ} (M : Enclose.Band V (Fin n)) (s : Schedule (Fin n)) :
    Enclose.ok M s = ok (mat M) s := by
  rw [ok,Stored.test_eq]
  rfl

theorem testB_eq (q : Enclose.Plain V 2) (s : Enclose.Order 5) (l : Enclose.Order 9) :
    Enclose.testB q s l = testB (plain q) s l := by
  simp only [Enclose.testB,ok_eq,Enclose.leftB,Enclose.rightB,fixed_eq,extend_eq,average_eq]
  rfl

theorem testT_eq (q : Enclose.Plain V 1) (s : Enclose.Order 4) (l : Enclose.Order 6) :
    Enclose.testT q s l = testT (plain q) s l := by
  simp only [Enclose.testT,ok_eq,Enclose.leftT,Enclose.rightT,fixed_eq,extend_eq,average_eq]
  rfl

theorem testU_eq (q : Enclose.Pivoted V) (x : Bound V) (s : Enclose.Order 5)
    (l : Enclose.Order 8) :
    Enclose.testU q x s l = testU (pivoted q) (pack x) s l := by
  simp only [Enclose.testU,ok_eq,Enclose.leftU,Enclose.rightU,mat_add,select_eq,fixed_eq,
    extend_eq,extra_eq,pivot_eq,diagonalAt_eq,offset_eq,average_eq]
  rfl

end CQC.Cover.Boxes.Output
