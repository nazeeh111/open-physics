import CQC.MatrixTable

/-! An independent readback of all the pivot coordinates.
This program does not evaluate a matrix or provide a proof. -/
open CQC.Cover.Boxes.Enclose.Words

private def unpack (n w : Nat) : String := Id.run do
  let mut digits := ""
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      for k in keys n w i j do
        digits := digits ++ toString k.val
  return digits

private def readTree (a b : Nat) : Tree → String
  | .leaf l h => "L " ++ unpack a l ++ " " ++ unpack b h
  | .first l h => "X " ++ readTree a b l ++ " " ++ readTree a b h
  | .second l h => "Z " ++ readTree a b l ++ " " ++ readTree a b h

def main (args : List String) : IO Unit := do
  if args.length != Archive.rows.length then throw (IO.userError "wrong row count")
  for p in Archive.rows, row in args do
    let (a,b) ← match row with
      | "B" => pure (5,9)
      | "T" => pure (4,6)
      | "U" => pure (5,8)
      | _ => throw (IO.userError "unknown system")
    IO.println s!"{p.nx} {p.nz} {p.nw} {p.nr} {readTree a b p.tree}"
