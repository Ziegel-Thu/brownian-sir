import LSSNoiseProduct
import Mathlib.Data.Finset.Preimage

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def lssRank {d : ℕ} (i : Lattice d) : ℕ :=
  @Encodable.encode _ (Encodable.ofCountable _) i

theorem lssRank_injective (d : ℕ) : Function.Injective (@lssRank d) :=
  @Encodable.encode_injective _ (Encodable.ofCountable _)

def lssPast {d : ℕ} (i : Lattice d) : Finset (Lattice d) :=
  (Finset.range (lssRank i)).preimage lssRank (lssRank_injective d).injOn

@[simp] theorem lss_mem_past {d : ℕ} {i j : Lattice d} :
    j ∈ lssPast i ↔ lssRank j < lssRank i := by simp [lssPast]

/-- The prefix identity lets one peel the latest site. -/
def LSSRankStep {d : ℕ} (ν : Measure (SeedField d)) (p : ℝ) : Prop :=
  ∀ (i : Lattice d) (I : Finset (Lattice d)), I ⊆ lssPast i →
    ∀ b : Lattice d → Set Bool,
    ν (lssSiteTrue i ∩ lssAllowed I b) = ENNReal.ofReal p * ν (lssAllowed I b)

def lssBitMass (p : ℝ) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal p else ENNReal.ofReal (1-p)

def LSSTriangularEnlargement {d : ℕ} (ν : Measure (SeedField d)) (p : ℝ) : Prop :=
  ∃ (W : Type) (_ : MeasurableSpace W) (ρ : Measure W), IsProbabilityMeasure ρ ∧
    ∃ (T : SeedField d × W → SeedField d), Measurable T ∧
    (∀ y w, seedSet y ⊆ seedSet (T (y,w))) ∧
    LSSRankStep (Measure.map T (ν.prod ρ)) p

theorem lss_seq_of_triangular_and_masks (d : ℕ)
    (build : ∀ (ν : Measure (SeedField d)) [IsProbabilityMeasure ν] (p : ℝ),
      0 < p → p < 1 → LSSFiniteConditionalUpper d ν p → LSSTriangularEnlargement ν p)
    (masks : ∀ (ν : Measure (SeedField d)) [IsProbabilityMeasure ν] (p : ℝ),
      0 < p → p < 1 → LSSRankStep ν p → BernoulliSites d p ν) :
    LSSSequentialCouplingLeaf d := by
  intro μ hμ p hp hp1 J
  letI := J.prob
  let ν := Measure.map Prod.snd J.joint
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  obtain ⟨W, mW, ρ, hρ, T, hT, hle, hstep⟩ := build ν p hp hp1 J.uniform
  letI := hρ
  let F : ((SeedField d × SeedField d) × W) → (SeedField d × SeedField d) :=
    fun x => (x.1.1,T (x.1.2,x.2))
  let G : ((SeedField d × SeedField d) × W) → (SeedField d × W) :=
    fun x => (x.1.2,x.2)
  have hG : Measurable G := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk (hT.comp hG)
  have hGmap : Measure.map G (J.joint.prod ρ) = ν.prod ρ := by
    change Measure.map (Prod.map Prod.snd id) (J.joint.prod ρ) = ν.prod ρ
    simpa [ν] using (Measure.map_prod_map J.joint ρ measurable_snd measurable_id).symm
  have hsnd : Measure.map Prod.snd (Measure.map F (J.joint.prod ρ)) =
      Measure.map T (ν.prod ρ) := by
    rw [Measure.map_map measurable_snd hF, ← hGmap, Measure.map_map hT hG]
    rfl
  letI : IsProbabilityMeasure (Measure.map T (ν.prod ρ)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  refine ⟨Measure.map T (ν.prod ρ), Measure.map F (J.joint.prod ρ),
    masks _ p hp hp1 hstep, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, hsnd, ?_⟩
  · rw [Measure.map_map measurable_fst hF]
    change Measure.map (Prod.fst ∘ Prod.fst) (J.joint.prod ρ) = μ
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    exact J.original
  · have hm : MeasurableSet {xy : SeedField d × SeedField d | seedSet xy.1 ⊆ seedSet xy.2} := by
      change MeasurableSet {xy : SeedField d × SeedField d | ∀ i : Lattice d, xy.1 i = true → xy.2 i = true}
      rw [show {xy : SeedField d × SeedField d | ∀ i : Lattice d, xy.1 i = true → xy.2 i = true} =
        ⋂ i : Lattice d, {xy | xy.1 i = true → xy.2 i = true} by ext; simp]
      exact MeasurableSet.iInter fun i =>
        (((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton _)).imp
          (((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton _))
    apply (ae_map_iff hF.aemeasurable hm).mpr
    have hj : ∀ᵐ x ∂J.joint.prod ρ, seedSet x.1.1 ⊆ seedSet x.1.2 := by
      apply (ae_map_iff measurable_fst.aemeasurable hm).mp
      simpa [Measure.map_fst_prod] using J.below
    filter_upwards [hj] with x hx
    exact hx.trans (hle x.1.2 x.2)

#print axioms lss_seq_of_triangular_and_masks
end SIR
