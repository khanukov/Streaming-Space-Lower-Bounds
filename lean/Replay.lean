-- Replay method adapted from the MCSP-136 verification driver. See notices/MCSP136-MIT.txt.
import Lean
import Lean.Replay
open Lean

/-- Load the direct imports only, then recheck the project declarations. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (modData, _) ← readModuleData (← findOLean `LocalRank)
  let base ← importModules modData.imports {}
  let mut batch : Std.HashMap Name ConstantInfo := {}
  for decl in modData.constants do
    if !(base.contains decl.name) then batch := batch.insert decl.name decl
  let fresh ← base.replay batch
  let mut audit : CollectAxioms.State := {}
  let mut num := 0
  for (key, decl) in batch do
    if decl matches .thmInfo _ then
      if (fresh.toKernelEnv.find? key).isNone then throw (IO.userError s!"missing {key}")
      let (_, next) := ((CollectAxioms.collect key).run fresh).run audit
      audit := next
      num := num + 1
  for key in [`LocalRank.Slots.kernel, `LocalRank.Slots.full_iff, `LocalRank.concrete,
      `LocalRank.paired_kernel, `LocalRank.Mask.monochromatic,
      `LocalRank.Coloring.coverage, `LocalRank.Coloring.weighted_bound,
      `LocalRank.flip_involutive, `LocalRank.flip_add, `LocalRank.paired_opposite_full,
      `LocalRank.Slots.opposite_selected, `LocalRank.concrete_opposite_kernel,
      `LocalRank.Slots.both_full_iff] do
    unless batch.contains key do throw (IO.userError s!"missing target {key}")
  for ax in audit.axioms do
    unless [`Classical.choice, `propext, `Quot.sound].contains ax do
      throw (IO.userError s!"axiom outside allowlist: {ax}")
  IO.println s!"LocalRank kernel replay and axiom audit passed ({num} theorem declarations, including helpers)"
