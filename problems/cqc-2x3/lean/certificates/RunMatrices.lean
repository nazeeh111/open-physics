import CQC.MatrixExecution

/-! Numerical execution of selected records. The proof of the checker
and the kernel verification of a particular result are separate. -/
open CQC.Cover.Boxes CQC.Cover.Boxes.Recorded

def main (args : List String) : IO Unit := do
  let out ← IO.getStdout
  if args.isEmpty then throw (IO.userError "expected one or more zero-based indices")
  let mut seen : Std.HashSet Nat := {}
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError "index must be a natural number")
    if seen.contains n then throw (IO.userError s!"repeated address {n}")
    seen := seen.insert n
    if h : n < 1753 then
      let i : Fin 1753 := ⟨n,h⟩
      let r := Index.entry i
      let p := Enclose.Words.Archive.input i
      unless MatrixExecution.run i do
        throw (IO.userError s!"matrix test failed at address {n}")
      let a := r.region
      out.putStrLn s!"{n} {a.left} {a.right} {a.low} {a.high} {Enclose.Words.count p.tree} passed"
      out.flush
    else
      throw (IO.userError s!"address {n} outside the table")
