import Lean
import Lean.Replay
open Lean

/-! Independent read-only replay of compiler output into an environment
that contains its external dependencies only. Never add a declaration
to a project module or change any compiler output. -/

def audit (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut names : NameSet := {}
  let mut input : Array (Name × ModuleData) := #[]
  for n in args do
    let modName := n.toName
    if names.contains modName then throw <| IO.userError s!"duplicate module {n}"
    names := names.insert modName
    let path ← Lean.findOLean modName
    let (m, _) ← Lean.readModuleData path
    input := input.push (modName, m)
  let mut external : NameSet := {}
  for (_, m) in input do
    for i in m.imports do
      if !names.contains i.module then external := external.insert i.module
  let imports : Array Import := external.toList.toArray.map (fun n => {module := n})
  IO.println s!"Loaded {input.size} checked files and found {imports.size} external imports."
  let mut env ← Lean.importModules imports {}
  let mut total := 0
  let mut excluded := 0
  let mut repeated := 0
  for (n,m) in input do
    let mut pending : Std.HashMap Name ConstantInfo := {}
    for ci in m.constants do
      if ci.isUnsafe || ci.isPartial then
        excluded := excluded + 1
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"unexpected axiom {ci.name}"
      for bad in [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat] do
        if ci.getUsedConstantsAsSet.contains bad then
          throw <| IO.userError s!"unexpected dependency {bad} of {ci.name}"
      if let some prev := env.toKernelEnv.find? ci.name then
        if prev.type != ci.type || prev.value? != ci.value? then
          throw <| IO.userError s!"mismatched declaration {ci.name}"
        repeated := repeated + 1
      else
        pending := pending.insert ci.name ci
    if pending.isEmpty then throw <| IO.userError s!"no fresh declarations in {n}"
    env ← Lean.Environment.replay pending env
    -- Keep every checked declaration. Use a fresh elaborator for the next file
    -- so the private-name table of one module cannot collide with another.
    env := Lean.Environment.ofKernelEnv env.toKernelEnv
    for (key,ci) in pending do
      let some actual := env.toKernelEnv.find? key | throw <| IO.userError s!"missing {key}"
      if actual.type != ci.type || actual.value? != ci.value? then
        throw <| IO.userError s!"kernel result differs at {key}"
    total := total + pending.size
    IO.println s!"Replayed {n} ({pending.size})"
    (← IO.getStdout).flush
  IO.println s!"Passed {input.size} modules with {total} replayed, {repeated} repeated and {excluded} excluded declarations."

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "provide one or more module names in dependency order"
  audit args
