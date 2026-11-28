import ExtremalQR
import Lean.Util.CollectAxioms

/-! Check the union of the transitive axiom dependencies of the public project
theorems. Shared dependencies are traversed once. Private helper proofs are
checked whenever a public declaration uses them. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let names := (env.constants.toList.filterMap fun (name, ci) =>
    if (`ExtremalQR).isPrefixOf name && ci.isTheorem && !name.isInternal then
      some name
    else none).toArray.qsort (fun a b => a.toString < b.toString)
  if names.isEmpty then throwError "No public project theorems found"
  let work : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := ((work.run env).run {})
  for a in state.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  for name in names do logInfo m!"{name}"
  logInfo m!"Checked {names.size} public theorems. Axioms used: {state.axioms}."
