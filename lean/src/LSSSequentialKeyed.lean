import LSSSequentialCalibration

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def lssKey (d : ℕ) := Σ i : Lattice d, lssPastField i
abbrev lssKeyField (d : ℕ) := lssKey d → Bool

def lssKeyLaw {d : ℕ} (r : lssKey d → unitInterval) : Measure (lssKeyField d) :=
  Measure.infinitePi (fun j => bernoulliMeasure true false (r j))

instance lssKeyLaw_prob {d : ℕ} (r : lssKey d → unitInterval) :
    IsProbabilityMeasure (lssKeyLaw r) := by unfold lssKeyLaw; infer_instance

def lssKeyEvent {d : ℕ} (j : lssKey d) : Set (lssKeyField d) := {w | w j = true}

theorem lssKeyEvent_measurable {d : ℕ} (j : lssKey d) :
    MeasurableSet (lssKeyEvent j) := by
  change MeasurableSet ((fun w : lssKeyField d => w j) ⁻¹' {true})
  exact (measurable_pi_apply j) (measurableSet_singleton true)

theorem lssKeyLaw_mass {d : ℕ} (r : lssKey d → unitInterval) (j : lssKey d) :
    lssKeyLaw r (lssKeyEvent j) = ENNReal.ofReal (r j).val := by
  change lssKeyLaw r ((fun w : lssKeyField d => w j) ⁻¹' {true}) = _
  rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton true)]
  rw [lssKeyLaw,Measure.infinitePi_map_eval]
  simp [unitInterval.toNNReal,ENNReal.ofReal]
  apply Subtype.ext
  change (r j).val = (((r j).val.toNNReal : NNReal) : ℝ)
  exact (Real.coe_toNNReal _ (r j).property.1).symm

def lssKeyLift {d : ℕ} (yw : SeedField d × lssKeyField d) : SeedField d :=
  fun i => yw.1 i || yw.2 ⟨i,lssPrefix i yw.1⟩

theorem lssKeyLift_measurable (d : ℕ) : Measurable (@lssKeyLift d) := by
  apply measurable_pi_lambda
  intro i
  have hi (b : Bool) :
      {yw : SeedField d × lssKeyField d | lssKeyLift yw i = b} =
      ⋃ a : lssPastField i, (lssPrefixEvent i a) ×ˢ
        (univ : Set (lssKeyField d)) ∩
          {yw | (yw.1 i || yw.2 ⟨i,a⟩) = b} := by
    ext yw
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨lssPrefix i yw.1,⟨rfl,mem_univ _⟩,h⟩
    · intro h
      obtain ⟨a, ha, hb⟩ := mem_iUnion.mp h
      have hh : lssPrefix i yw.1 = a := ha.1
      simpa [lssKeyLift,hh] using hb
  apply measurable_to_countable'
  intro b
  change MeasurableSet {yw : SeedField d × lssKeyField d | lssKeyLift yw i = b}
  rw [hi]
  apply MeasurableSet.iUnion
  intro a
  refine ((lssPrefixEvent_measurable i a).prod MeasurableSet.univ).inter ?_
  have h₁ : Measurable (fun yw : SeedField d × lssKeyField d => yw.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun yw : SeedField d × lssKeyField d => yw.2 ⟨i,a⟩) :=
    (measurable_pi_apply (⟨i,a⟩ : lssKey d)).comp measurable_snd
  have ho : Measurable (fun z : Bool × Bool => z.1 || z.2) := Measurable.of_discrete
  exact (ho.comp (h₁.prodMk h₂)) (measurableSet_singleton b)

theorem lssKeyLift_above {d : ℕ} (y : SeedField d) (w : lssKeyField d) :
    seedSet y ⊆ seedSet (lssKeyLift (y,w)) := by
  intro i h
  change lssKeyLift (y,w) i = true
  simp [lssKeyLift,show y i = true from h]

def lssFixPrefix {d : ℕ} (i : Lattice d) (a : lssPastField i) : SeedField d :=
  fun j => if h : j ∈ lssPast i then a ⟨j,h⟩ else false

theorem lssFixPrefix_earlier {d : ℕ} {i j : Lattice d} (a : lssPastField i)
    {y : SeedField d} (hy : y ∈ lssPrefixEvent i a) (hj : j ∈ lssPast i) :
    y j = lssFixPrefix i a j ∧ lssPrefix j y = lssPrefix j (lssFixPrefix i a) := by
  have he (k : Lattice d) (hk : k ∈ lssPast i) : y k = lssFixPrefix i a k := by
    simpa only [lssFixPrefix,lssPrefix,dif_pos hk] using congrFun hy ⟨k,hk⟩
  refine ⟨he j hj,?_⟩
  funext k
  exact he k (lss_mem_past.mpr ((lss_mem_past.mp k.property).trans (lss_mem_past.mp hj)))

def lssFrozenMask {d : ℕ} (i : Lattice d) (a : lssPastField i)
    (I : Finset (Lattice d)) (b : Lattice d → Set Bool) : Set (lssKeyField d) :=
  (fun w => lssKeyLift (lssFixPrefix i a,w)) ⁻¹' lssAllowed I b

theorem lssFrozenMask_measurable {d : ℕ} (i : Lattice d) (a : lssPastField i)
    (I : Finset (Lattice d)) (b : Lattice d → Set Bool) :
    MeasurableSet (lssFrozenMask i a I b) :=
  ((lssKeyLift_measurable d).comp (measurable_const.prodMk measurable_id))
    (lssAllowed_measurable I b)

theorem lss_frozen_mask_apply {d : ℕ} {i : Lattice d} {a : lssPastField i} {I : Finset (Lattice d)}
    (hI : I ⊆ lssPast i) (b : Lattice d → Set Bool) {y : SeedField d}
    (hy : y ∈ lssPrefixEvent i a) (w : lssKeyField d) :
    lssKeyLift (y,w) ∈ lssAllowed I b ↔ w ∈ lssFrozenMask i a I b := by
  change (∀ j ∈ I, lssKeyLift (y,w) j ∈ b j) ↔
    (∀ j ∈ I, lssKeyLift (lssFixPrefix i a,w) j ∈ b j)
  apply forall₂_congr
  intro j hj
  obtain ⟨h₁,h₂⟩ := lssFixPrefix_earlier a hy (hI hj)
  simp [lssKeyLift,h₁,h₂]

#print axioms lssKeyLift_measurable
#print axioms lss_frozen_mask_apply
end SIR
