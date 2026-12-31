import ExactKCut

/-!
Run with `lake env lean scripts/AxiomAudit.lean`. Fails if a declaration of this library depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound` (so also on `sorry`).
-/

open Lean in
run_cmd do
  let names := (← getEnv).constants.fold (init := #[]) fun acc name _ =>
    if (`ExactKCut).isPrefixOf name then acc.push name else acc
  if names.isEmpty then throwError "no declarations found"
  for name in names do
    let bad := (← Elab.Command.liftCoreM (collectAxioms name)).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless bad.isEmpty do throwError "{name} depends on {bad.toList}"
  logInfo m!"{names.size} declarations checked; only the three standard axioms are used"
