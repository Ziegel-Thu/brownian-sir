import ExternalLSS
import Lean

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

/-- Only deterministic geometry enters this certificate. The single event
works for every clock field, and is downward closed under seed inclusion. -/
structure DSDeterministicEncapsulation (d : ℕ) where
  kappa : ℝ
  kappa_gt_one : 1 < kappa
  event : Set (SeedField d)
  event_measurable : MeasurableSet event
  downward : ∀ x y : SeedField d, seedSet x ⊆ seedSet y → y ∈ event → x ∈ event
  region : SeedField d → Set (Lattice d)
  finite_components : ∀ s ∈ event, FiniteNNComponents (region s)
  blue_contained : ∀ s ∈ event, ∀ h : ExternalSSPInput d,
    ExternalSSPAdmissible kappa (seedSet s) h → h.everBlue ⊆ region s

def DSIIDEncapsulationLeaf {d : ℕ} (G : DSDeterministicEncapsulation d) : Prop :=
  ∃ p0 C : ℝ, 0 < p0 ∧ p0 ≤ 1 ∧ 0 < C ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ p0 → ∀ ν : Measure (SeedField d), BernoulliSites d p ν →
      ENNReal.ofReal (1 - C*p) ≤ ν G.event

/-- The two stated leaves suffice for the exact existing interface, even
though the original law is only dominated, not independent. -/
theorem ds_original_of_deterministic_and_iid (d : ℕ) (_hd : 2 ≤ d)
    (G : DSDeterministicEncapsulation d)
    (hG : DSIIDEncapsulationLeaf G) :
    Nonempty (ExternalEncapsulation d) := by
  obtain ⟨p0,C,hp0,hp1,hC,hIID⟩ := hG
  refine ⟨{
    kappa := G.kappa
    threshold := p0
    constant := C
    kappa_gt_one := G.kappa_gt_one
    threshold_pos := hp0
    threshold_le_one := hp1
    constant_pos := hC
    event := G.event
    event_measurable := G.event_measurable
    region := G.region
    finite_components := G.finite_components
    blue_contained := G.blue_contained
    probability_lower := ?_ }⟩
  intro μ hμ p hp hp' hdom
  obtain ⟨ν,π,hν,hπ,hfst,hsnd,hsub⟩ := hdom
  have hmeas := G.event_measurable
  have hpull : (Prod.snd ⁻¹' G.event : Set (SeedField d × SeedField d)) ≤ᵐ[π] Prod.fst ⁻¹' G.event := by
    filter_upwards [hsub] with xy hxy hseed
    exact G.downward xy.1 xy.2 hxy hseed
  have hbound := measure_mono_ae hpull
  rw [← Measure.map_apply measurable_snd hmeas,← Measure.map_apply measurable_fst hmeas,hsnd,hfst] at hbound
  exact (hIID p hp hp' ν hν).trans hbound

#print axioms ds_original_of_deterministic_and_iid
end SIR

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels ``SIR.DSOriginalStatement
  let new ← mkConstWithFreshMVarLevels ``SIR.ds_original_of_deterministic_and_iid
  forallTelescopeReducing old fun args goal => do
    forallTelescope (← inferType (mkAppN new args)) fun leaves result => do
      unless leaves.size == 2 do throwError "Expected two DS leaves."
      unless (← isDefEq goal result) do throwError "DS original type mismatch."
      logInfo "Exact original Dauvergne–Sly interface assembled from the deterministic and iid leaves."
