import DSBaseScalePatch

noncomputable section
namespace SIR

def DSAnnularSuccessorLeaf {d : ℕ} (P : DSMultiscaleBlueprint d) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) →
    ∀ k, Nonempty (DSFiniteScalePatchFamily P s k) →
      Nonempty (DSFiniteScalePatchFamily P s (k+1))

theorem ds_annular_finite_patches_from_successor (d Q : ℕ)
    (hd : 2 ≤ d) (hQd : 8*d ≤ Q)
    (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb0 : d ≤ b 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (hsucc : DSAnnularSuccessorLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ)) :
    DSFinitePatchesLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ) := by
  intro s hs K
  induction K with
  | zero => exact ds_annular_zero_patch hd hQd b g hb hg hb0 hg0 κ hκ hκ' s
  | succ K ih => exact hsucc s hs K ih

theorem ds_original_from_annular_successor (d : ℕ) (hd : 2 ≤ d)
    (Q : ℕ) (hQ : 24 ≤ Q) (hQd : 8*d ≤ Q)
    (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb8 : ∀ n, 8*b n ≤ dsQuadraticScales Q n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (hb0 : d ≤ b 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (hsucc : DSAnnularSuccessorLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ)) :
    Nonempty (ExternalEncapsulation d) :=
  ds_original_from_annular_finite_patches d hd Q hQ hQd b g hb hg hb8 hg8 κ hκ
    (ds_annular_finite_patches_from_successor d Q hd hQd b g hb hg hb0 hg0 κ hκ hκ' hsucc)

#print axioms ds_original_from_annular_successor
end SIR

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels ``SIR.DSOriginalStatement
  let new ← mkConstWithFreshMVarLevels ``SIR.ds_original_from_annular_successor
  forallTelescopeReducing old fun args goal => do
    forallTelescope (← inferType (mkAppN new args)) fun conditions result => do
      unless conditions.size == 15 do throwError "Unexpected successor reduction arity."
      unless (← isDefEq goal result) do throwError "Successor reduction differs from original."
      logInfo "Original DS type validated after sparse and stage zero closure."
