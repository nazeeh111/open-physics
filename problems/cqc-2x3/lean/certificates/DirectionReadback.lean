import CQC.DirectionTable

/-! Inspect the generated strings before any mathematical tests. -/
open CQC.Cover.Boxes.Recorded.Sweep.Archive

private def writeRow (r : Raw) : IO Unit := do
  IO.println r.1
  IO.print r.2

def main : IO Unit := do
  for (back,front) in rows do
    writeRow back
    match front with
    | some p => writeRow p
    | none => IO.println "none"
