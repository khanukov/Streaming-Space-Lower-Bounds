-- Replay method adapted from the MCSP-136 verification driver. See notices/MCSP136-MIT.txt.
import Lean
import Lean.Replay
open Lean

/-- Load the direct imports only, then recheck the project declarations. -/
def verifyModule (modName : Name) (targets : List Name) : IO Unit := do
  let (modData, _) ← readModuleData (← findOLean modName)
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
  for key in targets do
    unless batch.contains key do throw (IO.userError s!"missing target {key}")
  for ax in audit.axioms do
    unless [`Classical.choice, `propext, `Quot.sound].contains ax do
      throw (IO.userError s!"axiom outside allowlist: {ax}")
  IO.println s!"{modName} kernel replay and axiom audit passed ({num} theorem declarations, including helpers)"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  verifyModule `LocalRank [
    `LocalRank.Slots.kernel,
    `LocalRank.Slots.full_iff,
    `LocalRank.concrete,
    `LocalRank.paired_kernel,
    `LocalRank.Coloring.coverage,
    `LocalRank.Coloring.weighted_bound,
    `LocalRank.flip_involutive,
    `LocalRank.flip_add,
    `LocalRank.paired_opposite_full,
    `LocalRank.Slots.opposite_selected,
    `LocalRank.concrete_opposite_kernel,
    `LocalRank.Slots.both_full_iff]
  verifyModule `Consequences [
    `LocalRank.ai_gt,
    `LocalRank.paired_dimensions,
    `LocalRank.paired_exact,
    `LocalRank.Slots.dimensions,
    `LocalRank.Slots.balanced,
    `LocalRank.Slots.exact_immunity]
  verifyModule `Layer [
    `LocalRank.Layer.kernel,
    `LocalRank.Layer.full_iff,
    `LocalRank.Layer.index]
  verifyModule `Transfer [
    `LocalRank.Transfer.anchors_iff,
    `LocalRank.Transfer.simultaneous,
    `LocalRank.Transfer.lift_kernel,
    `LocalRank.Transfer.lift_dimension,
    `LocalRank.Transfer.owners,
    `LocalRank.Transfer.two_rows,
    `LocalRank.Transfer.triangular_unique]
  verifyModule `FieldTransfer [
    `LocalRank.FieldTransfer.signed_kernel,
    `LocalRank.FieldTransfer.signed_dimension,
    `LocalRank.FieldTransfer.triangular_kernel,
    `LocalRank.FieldTransfer.triangular_dimension]
