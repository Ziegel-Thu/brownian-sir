import DSFilledComponents

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

/-- Abstract multiscale radii. Choosing the actual scales, and proving the
deterministic speed comparison and sparse-seed bounds, are separate leaves. -/
structure DSMultiscaleBlueprint (d : ℕ) where
  annulus : ℕ → Lattice d → Finset (Lattice d)
  inner : ℕ → Lattice d → Set (Lattice d)
  guard : ℕ → Lattice d → Set (Lattice d)
  inner_mono : ∀ x, Monotone (fun n => inner n x)
  guard_mono : ∀ x, Monotone (fun n => guard n x)
  kappa : ℝ
  kappa_gt_one : 1 < kappa

def DSMultiscaleBlueprint.region {d : ℕ} (P : DSMultiscaleBlueprint d) (s : SeedField d) :
    Set (Lattice d) := dsFill (dsEngulf P.annulus P.inner (seedSet s))

def DSMultiscaleBlueprint.guardRegion {d : ℕ} (P : DSMultiscaleBlueprint d) (s : SeedField d) :
    Set (Lattice d) := dsFill (dsEngulf P.annulus P.guard (seedSet s))

def DSMultiscaleBlueprint.event {d : ℕ} (P : DSMultiscaleBlueprint d) : Set (SeedField d) :=
  {s | DSAllCarved P.annulus (seedSet s)} ∩
  ({s | 0 ∉ P.guardRegion s} ∩ {s | FiniteNNComponents (P.region s)})

def DSBlueprintCapture {d : ℕ} (P : DSMultiscaleBlueprint d) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) → 0 ∉ P.guardRegion s →
    ∀ h : ExternalSSPInput d, ExternalSSPAdmissible P.kappa (seedSet s) h →
      h.everBlue ⊆ P.region s

def ds_blueprint_det {d : ℕ} (P : DSMultiscaleBlueprint d) (hc : DSBlueprintCapture P) :
    DSDeterministicEncapsulation d where
  kappa := P.kappa
  kappa_gt_one := P.kappa_gt_one
  event := P.event
  event_measurable :=
    (ds_allCarved_measurable P.annulus).inter
      (((ds_fill_measurable (ds_engulf_measurable P.annulus P.guard)) 0).compl.inter
        (ds_finite_components_measurable (ds_fill_measurable (ds_engulf_measurable P.annulus P.inner))))
  downward := by
    intro x y hsub hy
    have hY : DSAllCarved P.annulus (seedSet y) := hy.1
    refine ⟨ds_allCarved_downward _ hsub hY,fun hx => hy.2.1 (ds_fill_mono
      (ds_engulf_monotone_of_carved P.annulus P.guard P.guard_mono hsub hY) hx),?_⟩
    exact ds_finite_components_mono (ds_fill_mono
      (ds_engulf_monotone_of_carved P.annulus P.inner P.inner_mono hsub hY)) hy.2.2
  region := P.region
  finite_components := fun _ hs => hs.2.2
  blue_contained := fun s hs => hc s hs.1 hs.2.1

def DSBlueprintSparse {d : ℕ} (P : DSMultiscaleBlueprint d) : Prop :=
  ∃ p0 C : ℝ, 0 < p0 ∧ p0 ≤ 1 ∧ 0 < C ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ p0 → ∀ ν : Measure (SeedField d), BernoulliSites d p ν →
      (∀ᵐ s ∂ν, DSAllCarved P.annulus (seedSet s)) ∧
      (∀ᵐ s ∂ν, FiniteNNComponents (P.region s)) ∧
      ENNReal.ofReal (1 - C*p) ≤ ν {s | 0 ∉ P.guardRegion s}

theorem ds_blueprint_iid {d : ℕ} (P : DSMultiscaleBlueprint d) (hc : DSBlueprintCapture P)
    (hs : DSBlueprintSparse P) : DSIIDEncapsulationLeaf (ds_blueprint_det P hc) := by
  obtain ⟨p0,C,hp0,hp1,hC,hs⟩ := hs
  refine ⟨p0,C,hp0,hp1,hC,?_⟩
  intro p hp hle ν hν
  obtain ⟨hcarve,hfinite,horigin⟩ := hs p hp hle ν hν
  have he : {s | 0 ∉ P.guardRegion s} ≤ᵐ[ν] P.event := by
    filter_upwards [hcarve,hfinite] with s hC hF hO
    exact ⟨hC,hO,hF⟩
  exact horigin.trans (measure_mono_ae he)

theorem ds_original_from_blueprint (d : ℕ) (hd : 2 ≤ d) (P : DSMultiscaleBlueprint d)
    (hc : DSBlueprintCapture P) (hs : DSBlueprintSparse P) :
    Nonempty (ExternalEncapsulation d) :=
  ds_original_of_deterministic_and_iid d hd (ds_blueprint_det P hc)
    (ds_blueprint_iid P hc hs)

#print axioms ds_blueprint_det
#print axioms ds_original_from_blueprint
end SIR
