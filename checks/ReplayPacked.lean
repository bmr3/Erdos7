import Lean.CoreM
import LeanChecker.Replay

/-!
Optional check for a collection of conventional (not 'module') proof files.
Read each file's declarations. Import only external dependencies. Run the
stock LeanChecker replayer on the union, in a single kernel environment.
The script is an IO tool, never imported by any of the proofs.
-/
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let files := args.map String.toName
  if files.isEmpty then throw <| IO.userError "No modules to check"
  let mut base : Array Import := #[]
  let mut all : Std.HashMap Name ConstantInfo := {}
  for f in files do
    let path ← findOLean f
    if (← (OLeanLevel.server.adjustFileName path).pathExists) then
      throw <| IO.userError "Only conventional files are supported"
    let parts ← readModuleDataParts #[path]
    let some (data,_) := parts[0]? | throw <| IO.userError "Missing data"
    for dep in data.imports do
      unless files.contains dep.module || base.any (fun x => x.module == dep.module) do
        base := base.push dep
    for name in data.constNames, ci in data.constants do
      if ci.isAxiom then throw <| IO.userError s!"Local axiom {name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"Incomplete proof {name}"
      for forbidden in [`Lean.trustCompiler,`Lean.ofReduceBool,`Lean.ofReduceNat] do
        if ci.getUsedConstantsAsSet.contains forbidden then
          throw <| IO.userError s!"Forbidden dependency {forbidden} in {name}"
      if let some prev := all[name]? then
        -- Independent imports may synthesize the same congruence lemma.
        -- Replay each proof under a fresh name, requiring identical types.
        match prev, ci with
        | .thmInfo a, .thmInfo b =>
          if a.type != b.type || a.levelParams != b.levelParams then
            throw <| IO.userError s!"Different types for {name}"
          let alt := f ++ name
          if all.contains alt then throw <| IO.userError s!"Duplicate {alt}"
          all := all.insert alt (.thmInfo {b with name := alt})
          IO.println s!"Replay repeated theorem {name} also as {alt}"
        | _, _ => throw <| IO.userError s!"Duplicate non-theorem {name}"
      else
        all := all.insert name ci
    IO.println s!"Read {f} ({data.constants.size} constants)"
  let (_, s) ← importModulesCore base |>.run
  let env ← finalizeImport s base {} 0 false false (isModule := true)
  for f in files do
    if env.header.moduleNames.contains f then throw <| IO.userError s!"Local pre-import {f}"
  IO.println s!"External direct imports {base.size}"
  (← IO.getStdout).flush
  let checked ← env.replay' all
  let mut count := 0
  for (n,ci) in all.toList do
    if !ci.isUnsafe && !ci.isPartial then
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing kernel constant {n}"
      count := count + 1
  IO.println s!"Checked {count} safe declarations in the kernel environment"
  for n in [`OddCoverPacked.mask_ok,`OddCoverPacked.slot_bcast,`OddCoverPacked.mix_floor,
      `OddCoverPacked.checked_bound,`OddCoverPacked.sixFuel,`OddCoverPacked.fuel_eq,
      `OddCoverPacked.checked0,
      `OddCoverPacked.checked1,
      `OddCoverPacked.checked2,
      `OddCoverPacked.checked3,
      `OddCoverPacked.checked4,
      `OddCoverPacked.checked5,
      `OddCoverPacked.checked6,
      `OddCoverPacked.checked7,
      `OddCoverPacked.checked8,
      `OddCoverPacked.checked9,
      `OddCoverPacked.checked10,
      `OddCoverPacked.checked11,
      `OddCoverPacked.checked12,
      `OddCoverPacked.checked13,
      `OddCoverPacked.checked14,
      `OddCoverPacked.checked15,
      `OddCoverPacked.checked16,
      `OddCoverPacked.checked17,
      `OddCoverPacked.checked18,
      `OddCoverPacked.checked19,
      `OddCoverPacked.checked20,
      `OddCoverPacked.checked21,
      `OddCoverPacked.checked22,
      `OddCoverPacked.checked23,
      `OddCoverPacked.checked24,
      `OddCoverPacked.checked25,
      `OddCoverPacked.checked26,
      `OddCoverPacked.checked27,
      `OddCoverPacked.checked28,
      `OddCoverPacked.checked29,
      `OddCoverPacked.checked30,
      `OddCoverPacked.checked31,
      `OddCoverPacked.checked32,
      `OddCoverPacked.checked33,
      `OddCoverPacked.checked34,
      `OddCoverPacked.checked35,
      `OddCoverPacked.checked36,
      `OddCoverPacked.checked37,
      `OddCoverPacked.checked38,
      `OddCoverPacked.checked39,
      `OddCoverPacked.checked40] do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
    IO.println s!"Kernel checked {n}"
  IO.println s!"PASS LeanChecker replay of {files.length} modules"
