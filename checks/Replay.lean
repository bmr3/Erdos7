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
  for n in [`OddCoverAudit.rank_ten_of_realization,`OddCoverAudit.strict,`OddCoverTail.tail12,
      `OddCoverShape.free_in_window,`OddCoverAnalytic.normalize_bound,`OddCoverCheckpoint.exact_layouts,
      `OddCoverTerminal.assignment,`OddCoverTerminal.projection,`OddCoverCheckpoint.pressure,
      `OddCoverMixed.explicit7_restrict,`OddCoverTriple.transfer,`OddCoverAnalytic.discarded_le,
      `OddCoverMargin.integrated_loss,`OddCoverMargin.lift_test,
      `OddCoverMargin.covers_of_finite,`OddCoverMargin.rank_ten_of_finite,
      `OddCoverShape.quarter,`OddCoverMargin.short_bound,`OddCoverMargin.fine_bound,
      `OddCoverMargin.forced_short,`OddCoverMargin.forced_moduli,`OddCoverMargin.rank_ten_without_four,
      `OddCoverMargin.margin_mono,`OddCoverMargin.full_iff,`OddCoverMargin.layouts_of_full,
      `OddCoverMargin.rank_ten_of_full,
      `OddCoverGap.uniform,`OddCoverQuantitative.aggregate_gap,`OddCoverQuantitative.goal_of_spatial,
      `OddCoverShape.region_geometry,`OddCoverShape.Region.reserve_eq,`OddCoverReserve.ordinary_assignment] do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
    IO.println s!"Kernel checked {n}"
  if files.contains `Upper14 then
    for n in [`OddCoverShape.Region.over_budget,`OddCoverShape.obstruction14,
        `OddCoverShape.goal_of_upper,`OddCoverShape.layouts_of_upper,`OddCoverShape.rank_ten_of_upper,
        `OddCoverReserve.all_reserves,`OddCoverShape.power_marks,`OddCoverMargin.enlarge,
        `OddCoverMargin.compact14_bound,`OddCoverShape.tensor] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `Direct14 then
    for n in [`OddCoverShape.Region.first_term_bound,`OddCoverShape.Slots.unique,
        `OddCoverShape.price_dom,`OddCoverShape.Region.bill_le_vertices,
        `OddCoverShape.Region.vertex_eq,`OddCoverShape.Site.separate_vertex,
        `OddCoverShape.upper_of_vertices,`OddCoverShape.goal_of_vertices,
        `OddCoverShape.layouts_of_vertices,`OddCoverShape.rank_ten_of_vertices,
        `OddCoverShape.goal_of_direct,`OddCoverShape.rank_ten_of_direct] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `Certificate15 then
    for n in [`OddCoverGroups.vertex_peaks,`OddCoverGroups.vertex_grouped,
        `OddCoverShape.direct_of_six,`OddCoverShape.Site.vertex_le_quote,
        `OddCoverSlots.profiles_card,`OddCoverSlots.basis15,`OddCoverSlots.compact_basis,
        `OddCoverSlots.dp_eq,`OddCoverSlots.mass_le_completed,
        `OddCoverGroups.vertex41,`OddCoverGroups.vertex_full,
        `OddCoverGroups.direct_of_certificate,`OddCoverGroups.goal_of_certificate,
        `OddCoverGroups.layouts_of_certificate,`OddCoverGroups.rank_ten_of_certificate,
        `OddCoverShape.direct_of_vertices,`OddCoverGroups.paid_prior,`OddCoverGroups.rank_ten_of_primary] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `Spatial16 then
    for n in [`OddCoverGroups.primary_partition16,`OddCoverCoarse.blend_prior,
        `OddCoverCoarse.primary_of_gate,`OddCoverInteger.paid_of_gate,
        `OddCoverCoarse.FiniteArrays16.sound,`OddCoverInteger.to_major,
        `OddCoverSecondary.covered,`OddCoverSecondary.special_of_leaf_gate,
        `OddCoverSummary.coarse_keys,`OddCoverSummary.middle_keys,`OddCoverSummary.ordinary_keys,
        `OddCoverSummary.ceilings_ok,`OddCoverSummary.funds_ok,`OddCoverSummary.regime_of_rows,
        `OddCoverSummary.primary_of_spatial,`OddCoverSummary.direct_of_spatial,
        `OddCoverSummary.goal_of_spatial,`OddCoverSummary.layouts_of_spatial,
        `OddCoverSummary.rank_ten_of_spatial,`OddCoverSummary.finite_spatial_iff,
        `OddCoverAnalytic.Offsets.universal_eq,`OddCoverInteger.AtomBound.sound] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `Checks16 then
    for n in [`OddCoverInteger.firstRate_exact,`OddCoverInteger.WeightMatch.table,
        `OddCoverInteger.round_le,`OddCoverInteger.Accuracy.atomic,
        `OddCoverSummary.spatial_of_checks,`OddCoverSummary.rank_ten_of_checks] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `Fixed16 then
    for n in [`OddCoverInteger.BaseEstimates16.accuracy,`OddCoverInteger.primary_of_rates,
        `OddCoverInteger.layouts_of_rates,`OddCoverInteger.rank_ten_of_rates,
        `OddCoverInteger.impossible16,`OddCoverInteger.index_counts16,
        `OddCoverInteger.all_supported,`OddCoverInteger.Sparse16.base,
        `OddCoverInteger.rank_ten_of_sparse] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  if files.contains `PriceCaps17 then
    for n in [`OddCoverInteger.sparse17,`OddCoverInteger.residual17_eq,
        `OddCoverInteger.rates17,`OddCoverInteger.arrays17,`OddCoverVectors.selected_max,
        `OddCoverVectors.global_ceiling17,`OddCoverAxes.bill_iff,`OddCoverAxes.base_iff,
        `OddCoverVectors.rank_ten_of_inner17] do
      if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel checked {n}"
  IO.println s!"PASS LeanChecker replay of {files.length} modules"
