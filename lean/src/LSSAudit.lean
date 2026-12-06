import External
import Lean

open Lean Meta Elab Command

/-- Downstream imports can still use the independently preserved original interface. -/
example : ∀ d k : ℕ, Nonempty (SIR.ExternalLSS d k) :=
  @SIR.liggett_schonmann_stacey

#print axioms SIR.liggett_schonmann_stacey
#print axioms SIR.LSS
#print axioms SIR.f_k_tendsto_zero
#print axioms SIR.Eencap_half

run_cmd liftTermElabM do
  let decl ← getConstInfo ``SIR.liggett_schonmann_stacey
  match decl with
  | .thmInfo _ => pure ()
  | _ => throwError "The public LSS declaration is not a theorem."
  let baseAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``SIR.liggett_schonmann_stacey, ``SIR.LSS, ``SIR.f_k_tendsto_zero,
      ``SIR.lss_actual_finiteNoise, ``SIR.lss_actual_sequential] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless baseAllowed.contains ax do
        throwError "{name} depends on a nonstandard axiom: {ax}"
  for name in [``SIR.dauvergne_sly_encapsulation, ``SIR.Eencap_blue_contained,
      ``SIR.Eencap_finite_components, ``SIR.Eencap_half] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless baseAllowed.contains ax do
        throwError "{name} depends on a nonstandard axiom: {ax}"
  logInfo "LSS is a proved theorem at its original name/type; only standard logical axioms."

run_cmd liftTermElabM do
  let now ← mkConstWithFreshMVarLevels ``SIR.liggett_schonmann_stacey
  let composed ← mkConstWithFreshMVarLevels ``SIR.lss_original_of_two_leaves
  forallTelescope (← inferType now) fun xs goal => do
    forallTelescope (← inferType (mkAppN composed xs)) fun leaves result => do
      unless leaves.size == 2 do throwError "Expected two LSS leaves."
      unless (← isDefEq result goal) do throwError "LSS composition type mismatch."
      logInfo "Lean matched the two-leaf composition to the original LSS type."

example : ∀ (d : ℕ) (_ : 2 ≤ d), Nonempty (SIR.ExternalEncapsulation d) :=
  SIR.dauvergne_sly_encapsulation
#print axioms SIR.dauvergne_sly_encapsulation
#print axioms SIR.Eencap_blue_contained
#print axioms SIR.Eencap_finite_components
