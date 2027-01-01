import CQC.RowParts

/-! Separate decoding from arithmetic. The type records a possible parsing
failure separately from the absence of a forward direction. In particular
a malformed forward string can never become an absent tail proof. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic Sweep

abbrev One := Bool × Option (Cell Ticket)
abbrev Pair := One × Option One

noncomputable def readOne (d : Direction) : One := (d.tight, Input.read d.text)

noncomputable def decode (p : PairProof) : Pair :=
  (readOne p.back, p.front.map readOne)

noncomputable def evaluate (e : Entry) (rev : Bool) (d : One) : Test :=
  Option.casesOn (motive := fun _ => Test) d.2 (.single false) fun c =>
    if d.1 then
      diskTree (fun t a b => Refined.branch e rev t (J.xVar a) (J.yVar b) (e.leaf a b))
        c I.zeroOne I.zeroOne (I.sym unit)
    else
      diskTree (fun t a b => piece e rev t (J.xVar a) (J.yVar b) (e.leaf a b))
        c I.zeroOne I.zeroOne (I.sym unit)

noncomputable def tests (e : Entry) (p : Pair) : Test :=
  .both (evaluate e true p.1) (Option.casesOn (motive := fun _ => Test) p.2
    (.single (decide (e.kind = .tail))) (evaluate e false))

theorem one_direction (e : Entry) (rev : Bool) (d : Direction) :
    evaluate e rev (readOne d) = direction e rev d := by
  delta direction evaluate readOne
  generalize Input.read d.text = cell
  cases cell <;> rfl

/-- All trees, whether their tests succeed or fail. -/
theorem original (e : Entry) (p : PairProof) :
    tests e (decode p) = disk e p := by
  unfold tests decode disk
  cases p.front with
  | none =>
    exact congrArg (fun v => Test.both v (.single (decide (e.kind = .tail)))) (one_direction e true p.back)
  | some f =>
    change Test.both (evaluate e true (readOne p.back)) (evaluate e false (readOne f)) =
      Test.both (direction e true p.back) (direction e false f)
    rw [one_direction, one_direction]

theorem selection {i : Address} {p : Pair} (h : decode (directions i) = p) :
    tests (Index.entry i) p = disk (Index.entry i) (directions i) := by
  rw [← h, original]

theorem subtree {i : Address} {p : Pair} {bits : List Bool}
    (h : decode (directions i) = p) :
    (tests (Index.entry i) p).checked bits ↔ (work i).checked (true :: bits) := by
  rw [selection h]
  rfl

theorem complete {i : Address} {p : Pair} (h : decode (directions i) = p)
    (proof : (tests (Index.entry i) p).checked []) :
    RowChecks.disk directions i = true := by
  rw [selection h, Test.root, disk_eq] at proof
  exact proof

/-- The unparsed direction may only be absent for a tail. -/
theorem missing (e : Entry) (b : One) (h : e.kind ≠ .tail) :
    (tests e (b, none)).run = false := by
  simp only [tests, Test.run, decide_eq_false h, Bool.and_false]

theorem malformed (e : Entry) (b : One) (t : Bool) :
    (tests e (b, some (t, none))).run = false := by
  change ((evaluate e true b).run && false) = false
  exact Bool.and_false _

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.one_direction
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.original
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.selection
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.subtree
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.complete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.missing
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.malformed
