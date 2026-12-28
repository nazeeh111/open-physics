import CQC.ArchiveTable

/-! A reproducible program that evaluates the indicated rows.
These messages do not declare theorems in Lean. -/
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
      let d := Concrete.directions i
      unless Concrete.row i do
        throw (IO.userError s!"numerical test failed at address {n}")
      let a := r.region
      let count := if d.front.isSome then 2 else 1
      out.putStrLn s!"{n} {a.left} {a.right} {a.low} {a.high} {Enclose.Words.count p.tree} {count} passed"
      out.flush
    else
      throw (IO.userError s!"address {n} outside the table")
