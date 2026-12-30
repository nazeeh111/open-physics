import CQC.ArchiveTable
import CQC.RecordU01

/-! Check the two children of an unrestricted first-coordinate split in
separate proof terms. The pivot data come from the original address. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Grid

def halfTest (r : Entry) (side : Bool) : Enclose.Recipe → Bool
  | .unrestricted (.first l h) =>
    let f := fun (s : Enclose.Steps 5 8) (a b : I) => Output.runU r s (r.leaf a b)
    if side then Cuts.run f h I.zeroOne.lastHalf I.zeroOne
    else Cuts.run f l I.zeroOne.firstHalf I.zeroOne
  | _ => false

theorem combineHalves (r : Entry) (hk : r.kind = .unrestricted) {p : Enclose.Recipe}
    (hl : halfTest r false p = true) (hh : halfTest r true p = true) :
    Output.check r p = true := by
  cases p with
  | bounded _ => simp [halfTest] at hl
  | tail _ => simp [halfTest] at hl
  | unrestricted t =>
    cases t with
    | leaf _ => simp [halfTest] at hl
    | second _ _ => simp [halfTest] at hl
    | first l h =>
      rw [Output.check,Bool.and_eq_true,Cuts.verify,Cuts.run,Bool.and_eq_true]
      exact ⟨decide_eq_true hk,hl,hh⟩

def recipe1331 := Enclose.Words.decode rU01_0060.kind (Enclose.Words.Archive.input 1331)

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.combineHalves
