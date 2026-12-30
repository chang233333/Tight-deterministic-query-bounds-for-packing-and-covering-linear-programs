import Lean

/-! Replay project declarations starting from external imports only. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := (args.takeWhile (· != "ROOTS")).map String.toName
  let roots := ((args.dropWhile (· != "ROOTS")).drop 1).map String.toName
  if targets.isEmpty || roots.isEmpty then throw (IO.userError "Empty proof selection")
  let mut ext : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let mut auxiliary := 0
  for m in targets do
    let file ← findOLean m
    let (info, _) ← readModuleData file
    IO.println s!"{m}  {info.constants.size}  {file}"
    for i in info.imports do
      unless targets.contains i.module || ext.any (·.module == i.module) do
        ext := ext.push i
    for c in info.constants do
      if c.isUnsafe || c.isPartial then
        auxiliary := auxiliary + 1
      else
        if c.isAxiom then throw (IO.userError s!"Project axiom {c.name}")
        if c.isTheorem then thms := thms.push c.name
        declarations := declarations.insert c.name c
  let start ← importModules ext {}
  for m in targets do
    if start.header.moduleNames.contains m then throw (IO.userError s!"Unexpected import {m}")
  let checked ← Environment.replay declarations start
  for n in thms do
    unless (checked.toKernelEnv.find? n).isSome do throw (IO.userError s!"Missing kernel theorem {n}")
  for n in roots do
    unless thms.contains n do throw (IO.userError s!"Missing proof {n}")
    let (axs, _) ← (collectAxioms n : CoreM _).toIO
      {fileName := "<replay>", fileMap := default} {env := checked}
    IO.println s!"{n} {axs}"
    for ax in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throw (IO.userError s!"Unapproved axiom {ax} in {n}")
  IO.println s!"Replayed {targets.length} modules, {declarations.size} safe declarations, {thms.size} theorem entries, {auxiliary} unsafe/partial compiler auxiliaries excluded"
