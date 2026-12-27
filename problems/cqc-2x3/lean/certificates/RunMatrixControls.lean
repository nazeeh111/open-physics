import CQC.OutputCheck
import CQC.RecordB01
import CQC.RecordT01
import CQC.RecordU01

set_option maxRecDepth 65536

open CQC.Cover.Boxes
open Recorded Enclose.Words

def trialOne (name : String) (r : Entry) (p : Input) (answer : Bool) : IO Unit := do
  let t ← IO.monoMsNow
  let ok := Output.test r p
  unless ok == answer do throw <| IO.userError s!"wrong result {name} {ok}"
  let out ← IO.getStdout
  let finish ← IO.monoMsNow
  out.putStrLn s!"{name} {ok} {finish - t}"
  out.flush

def main : IO Unit := do
  trialOne "rB01_0001" rB01_0001 ⟨3,4,0,0,(.leaf 0x32410324103241032410324103241032410324103241 0x324015678324015678324015678324105678324105678324105678324105678324105678324105678)⟩ true
  trialOne "rT01_0002" rT01_0002 ⟨5,0,0,54,(.leaf 0x302130213021302130213021302130213021 0x435201435201435201435201435201435201435201435201435201)⟩ true
  trialOne "rU01_0001" rU01_0001 ⟨2,4,4,4,(.leaf 0x31240312403124031240312403124031240312403124 0x430162574301625743016257430162574301625743016257430162574301625743016257)⟩ true
  trialOne "bad-rB01_0001" rB01_0001 ⟨3,4,0,0,.leaf 0 0⟩ false
  trialOne "bad-rT01_0002" rT01_0002 ⟨5,0,0,54,.leaf 0 0⟩ false
  trialOne "bad-rU01_0001" rU01_0001 ⟨2,4,4,4,.leaf 0 0⟩ false
