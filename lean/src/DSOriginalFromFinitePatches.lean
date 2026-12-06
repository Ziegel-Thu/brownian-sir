import DSConcreteSparse
import DSCaptureFromFiniteScales

noncomputable section
namespace SIR

/-- Once the deterministic finite patch lemma is established for these
actual annuli, no additional geometric or probabilistic leaves are needed. -/
theorem ds_original_from_annular_finite_patches (d : ℕ) (hd : 2 ≤ d)
    (Q : ℕ) (hQ : 24 ≤ Q) (hQd : 8*d ≤ Q)
    (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb8 : ∀ n, 8*b n ≤ dsQuadraticScales Q n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (κ : ℝ) (hκ : 1 < κ)
    (hf : DSFinitePatchesLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ)) :
    Nonempty (ExternalEncapsulation d) :=
  ds_original_from_blueprint d hd _
    (ds_blueprint_capture_of_finite_patches _ hf)
    (ds_annular_blueprint_sparse hd Q hQ hQd b g hb hg hb8 hg8 κ hκ)

#print axioms ds_original_from_annular_finite_patches
end SIR

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels ``SIR.DSOriginalStatement
  let new ← mkConstWithFreshMVarLevels ``SIR.ds_original_from_annular_finite_patches
  forallTelescopeReducing old fun args goal => do
    forallTelescope (← inferType (mkAppN new args)) fun conditions result => do
      unless conditions.size == 12 do throwError "Unexpected conditions in concrete DS reduction."
      unless (← isDefEq goal result) do throwError "Concrete DS type differs from original."
      logInfo "The original Dauvergne–Sly interface follows from finite patches at concrete sparse scales."
