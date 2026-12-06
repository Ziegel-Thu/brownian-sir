import LSSSequentialReduction

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def lssPastField {d : ℕ} (i : Lattice d) := lssPast i → Bool
deriving Fintype

def lssPrefix {d : ℕ} (i : Lattice d) (y : SeedField d) : lssPastField i := fun j => y j

def lssPrefixEvent {d : ℕ} (i : Lattice d) (a : lssPastField i) : Set (SeedField d) :=
  {y | lssPrefix i y = a}

theorem lssPrefixEvent_eq {d : ℕ} (i : Lattice d) (a : lssPastField i) :
    lssPrefixEvent i a = lssCylinder (lssPast i) (fun j => if h : j ∈ lssPast i then a ⟨j,h⟩ else false) := by
  ext y
  constructor
  · intro h j hj
    simpa only [lssPrefix,dif_pos hj] using congrFun h ⟨j,hj⟩
  · intro h
    funext j
    simpa only [lssPrefix,dif_pos j.property] using h j j.property

theorem lssPrefixEvent_measurable {d : ℕ} (i : Lattice d) (a : lssPastField i) :
    MeasurableSet (lssPrefixEvent i a) :=
  lssPrefixEvent_eq i a ▸ lssCylinder_measurable _ _

def lssPart {d : ℕ} (i : Lattice d) (a : lssPastField i) (b : Bool) : Set (SeedField d) :=
  {y | y i = b} ∩ lssPrefixEvent i a

theorem lssPart_measurable {d : ℕ} (i : Lattice d) (a : lssPastField i) (b : Bool) :
    MeasurableSet (lssPart i a b) := by
  change MeasurableSet ((fun y : SeedField d => y i) ⁻¹' {b} ∩ lssPrefixEvent i a)
  exact ((measurable_pi_apply i) (measurableSet_singleton b)).inter (lssPrefixEvent_measurable _ _)

theorem lssPart_partition {d : ℕ} (ν : Measure (SeedField d)) (i : Lattice d) (a : lssPastField i) :
    ν (lssPart i a true) + ν (lssPart i a false) = ν (lssPrefixEvent i a) := by
  have hd : Disjoint (lssPart i a true) (lssPart i a false) := by
    apply Set.disjoint_left.mpr
    intro y h1 h0
    have hbad : true = false := (show y i = true from h1.1).symm.trans h0.1
    contradiction
  rw [← measure_union hd (lssPart_measurable i a false)]
  congr 1
  ext y
  cases h : y i <;> simp [lssPart,h]

theorem lss_calibration_scalar (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) (h : a ≤ ENNReal.ofReal p * (a + b)) :
    ∃ r : unitInterval, a + ENNReal.ofReal r.val * b = ENNReal.ofReal p * (a + b) := by
  have hreal := (ENNReal.toReal_le_toReal ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ha,hb⟩))).mpr h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_add ha hb] at hreal
  let c := p * (a.toReal + b.toReal) - a.toReal
  have hc : 0 ≤ c := sub_nonneg.mpr hreal
  have hcb : c ≤ b.toReal := by
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le) (add_nonneg (ENNReal.toReal_nonneg : 0 ≤ a.toReal)
      (ENNReal.toReal_nonneg : 0 ≤ b.toReal))]
  let r := c / b.toReal
  have hr : 0 ≤ r := div_nonneg hc ENNReal.toReal_nonneg
  have hr1 : r ≤ 1 := by
    by_cases hh : b.toReal = 0
    · simp [r,hh]
    · exact (div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hh))).mpr hcb
  refine ⟨⟨r,hr,hr1⟩,?_⟩
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ha,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ha,hb⟩))).mp
  rw [ENNReal.toReal_add ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_add ha hb]
  change a.toReal + r * b.toReal = p * (a.toReal + b.toReal)
  have hrs : r * b.toReal = c := by
    by_cases hh : b.toReal = 0
    · simp [hh,le_antisymm (hcb.trans_eq hh) hc]
    · exact div_mul_cancel₀ _ hh
  rw [hrs]
  dsimp [c]
  ring

theorem lss_calibration_exists {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) (hu : LSSFiniteConditionalUpper d ν p)
    (i : Lattice d) (a : lssPastField i) :
    ∃ r : unitInterval, ν (lssPart i a true) + ENNReal.ofReal r.val * ν (lssPart i a false) =
      ENNReal.ofReal p * ν (lssPrefixEvent i a) := by
  have h : ν (lssPart i a true) ≤ ENNReal.ofReal p * ν (lssPrefixEvent i a) := by
    unfold lssPart
    rw [lssPrefixEvent_eq]
    exact hu i _ _ (by simp)
  rw [← lssPart_partition ν i a] at h ⊢
  exact lss_calibration_scalar p hp hp1 _ _ (measure_ne_top _ _) (measure_ne_top _ _) h

#print axioms lss_calibration_exists
end SIR
