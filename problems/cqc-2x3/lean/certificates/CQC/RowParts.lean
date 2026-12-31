import CQC.RowIntervals

/-!
A split of the *verification*, not a new choice of arithmetic.

An address can have thousands of cells. Keep the actual conjunction tree,
including the cuts and all the leaf inputs. A worker can prove a whole subtree
in the kernel. The only rule for joining two jobs takes siblings of the same
node in the same tree. Paths start at the root. False goes left, true right.
-/

namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic Sweep

inductive Test where
  | single (value : Bool)
  | both (left right : Test)

namespace Test

def run : Test → Bool
  | .single b => b
  | .both l r => l.run && r.run

def child : Test → Bool → Test
  | .single _, _ => .single false
  | .both l _, false => l
  | .both _ r, true => r

def atPath (t : Test) (path : List Bool) : Test :=
  path.foldl child t

def checked (t : Test) (path : List Bool) := (t.atPath path).run = true

theorem join (t : Test) (path : List Bool)
    (l : t.checked (path ++ [false])) (r : t.checked (path ++ [true])) :
    t.checked path := by
  simp only [checked, atPath, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
  revert l r
  cases path.foldl child t with
  | single b => exact fun hn _ => (Bool.false_ne_true hn).elim
  | both a b => exact fun hl hr => Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

theorem root (t : Test) : t.checked [] ↔ t.run = true := Iff.rfl

theorem past_leaf (b d : Bool) : ¬(single b).checked [d] := by
  cases d <;> exact Bool.false_ne_true

end Test

def matrixTree {α : Type} (f : α → I → I → Bool) : Cuts α → I → I → Test
  | .leaf x, a, b => .single (f x a b)
  | .first l h, a, b => .both (matrixTree f l a.firstHalf b) (matrixTree f h a.lastHalf b)
  | .second l h, a, b => .both (matrixTree f l a b.firstHalf) (matrixTree f h a b.lastHalf)

theorem matrixTree_eq {α : Type} (f : α → I → I → Bool) (c : Cuts α) (a b : I) :
    (matrixTree f c a b).run = Cuts.run f c a b := by
  induction c generalizing a b with
  | leaf _ => rfl
  | first l h hl hh | second l h hl hh =>
    rw [matrixTree, Test.run, Cuts.run, hl, hh]

def matrix (e : Entry) (w : Enclose.Words.Input) : Test :=
  match e.kind with
  | .bounded => matrixTree (fun s a b => Output.runB e s (e.leaf a b))
      (Enclose.Words.cuts 5 9 w w.tree) I.zeroOne I.zeroOne
  | .tail => matrixTree (fun s a b => Output.runT e s (e.leaf a b))
      (Enclose.Words.cuts 4 6 w w.tree) I.zeroOne I.zeroOne
  | .unrestricted => matrixTree (fun s a b => Output.runU e s (e.leaf a b))
      (Enclose.Words.cuts 5 8 w w.tree) I.zeroOne I.zeroOne

theorem matrix_eq (e : Entry) (w : Enclose.Words.Input) :
    (matrix e w).run = Output.test e w := by
  cases hk : e.kind <;>
    simp [matrix, hk, Output.test, Enclose.Words.decode, Output.check, Cuts.verify,
      matrixTree_eq]

def diskTree {α : Type} (p : α → I → I → I → Bool) : Cell α → I → I → I → Test
  | .leaf t, a, b, i => .single (p t a b i)
  | .first l h, a, b, i => .both (diskTree p l a.firstHalf b i) (diskTree p h a.lastHalf b i)
  | .second l h, a, b, i => .both (diskTree p l a b.firstHalf i) (diskTree p h a b.lastHalf i)
  | .line l h, a, b, i => .both (diskTree p l a b i.firstHalf) (diskTree p h a b i.lastHalf)

theorem diskTree_eq {α : Type} (p : α → I → I → I → Bool) (c : Cell α) (a b i : I) :
    (diskTree p c a b i).run = Cell.run p c a b i := by
  induction c generalizing a b i with
  | leaf _ => rfl
  | first l h hl hh | second l h hl hh | line l h hl hh =>
    rw [diskTree, Test.run, Cell.run, hl, hh]

def direction (e : Entry) (rev : Bool) (d : Direction) : Test :=
  match Input.read d.text with
  | none => .single false
  | some c =>
    if d.tight then
      diskTree (fun t a b => Refined.branch e rev t (J.xVar a) (J.yVar b) (e.leaf a b))
        c I.zeroOne I.zeroOne (I.sym unit)
    else
      diskTree (fun t a b => piece e rev t (J.xVar a) (J.yVar b) (e.leaf a b))
        c I.zeroOne I.zeroOne (I.sym unit)

theorem direction_eq (e : Entry) (rev : Bool) (d : Direction) :
    (direction e rev d).run = d.run e rev := by
  unfold direction Direction.run
  cases hr : Input.read d.text with
  | none => simp [Input.check, Refined.readTest, hr, Test.run]
  | some c =>
    by_cases h : d.tight = true
    · simp only [h, if_true, Refined.readTest, hr, diskTree_eq, Refined.test, Refined.equivalent]
    · simp only [if_neg h, Input.check, hr, diskTree_eq, Cell.cached_eq, Cell.test]

def disk (e : Entry) (d : PairProof) : Test :=
  .both (direction e true d.back) (match d.front with
    | none => .single (decide (e.kind = .tail))
    | some f => direction e false f)

theorem disk_eq (e : Entry) (d : PairProof) :
    (disk e d).run = d.run e := by
  cases hf : d.front <;> simp [disk, PairProof.run, Test.run, hf, direction_eq]

def work (i : Address) : Test :=
  .both (matrix (Index.entry i) (Enclose.Words.Archive.input i))
    (disk (Index.entry i) (directions i))

theorem exact_row (i : Address) : (work i).checked [] ↔ row i = true := by
  rw [Test.root, work, Test.run, matrix_eq, disk_eq]
  rfl

end CQC.Cover.Boxes.Recorded.Concrete.Fragments
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Test.join
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Test.past_leaf
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.matrix_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.direction_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.disk_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.exact_row
