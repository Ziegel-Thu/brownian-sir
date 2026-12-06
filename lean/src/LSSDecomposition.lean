import ExternalBase
import Lean


noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
namespace SIR

/-- A pattern on finitely many sites, with no implicit stationarity. -/
def lssCylinder {d : ℕ} (I : Finset (Lattice d)) (b : Lattice d → Bool) :
    Set (SeedField d) := {s | ∀ i ∈ I, s i = b i}

theorem lssCylinder_measurable {d : ℕ} (I : Finset (Lattice d)) (b : Lattice d → Bool) :
    MeasurableSet (lssCylinder I b) := by
  classical
  have heq : lssCylinder I b = ⋂ i ∈ I, (fun s : SeedField d => s i) ⁻¹' {b i} := by
    ext s
    simp [lssCylinder]
  rw [heq]
  exact I.measurableSet_biInter fun i _ => (measurable_pi_apply i) (measurableSet_singleton _)

/-- Uniform bound on the one-site conditional probability for every
finite cylinder not containing the site. Written without division to
include zero-probability cylinders. -/
def LSSFiniteConditionalUpper (d : ℕ) (ν : Measure (SeedField d)) (p : ℝ) : Prop :=
  ∀ (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool), i ∉ I →
    ν ({s | s i = true} ∩ lssCylinder I b) ≤ ENNReal.ofReal p * ν (lssCylinder I b)

/-- Keep the genuine input law in the first marginal. The second is the
field after adding independent thin noise, not claimed independent. -/
structure LSSNoisedLaw (d : ℕ) (μ : Measure (SeedField d)) (p : ℝ) where
  joint : Measure (SeedField d × SeedField d)
  prob : IsProbabilityMeasure joint
  original : Measure.map Prod.fst joint = μ
  below : ∀ᵐ xy ∂joint, seedSet xy.1 ⊆ seedSet xy.2
  uniform : LSSFiniteConditionalUpper d (Measure.map Prod.snd joint) p

def LSSFiniteNoiseLeaf (d k : ℕ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ (μ : Measure (SeedField d)) [IsProbabilityMeasure μ] (ε : ℝ),
      0 < ε → ε ≤ δ → KDependent d k μ → MarginalBound d μ ε →
        Nonempty (LSSNoisedLaw d μ p)

def LSSSequentialCouplingLeaf (d : ℕ) : Prop :=
  ∀ (μ : Measure (SeedField d)) [IsProbabilityMeasure μ] (p : ℝ),
    0 < p → p < 1 → LSSNoisedLaw d μ p → BernoulliDominated d μ p

theorem lss_constBernoulli (d : ℕ) (c : Bool) :
    BernoulliSites d (if c then 1 else 0) (Measure.dirac (fun _ : Lattice d => c)) := by
  refine ⟨inferInstance,?_,?_,?_,?_⟩
  · cases c <;> norm_num
  · cases c <;> norm_num
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro I A hA
    by_cases hmem : ∀ i ∈ I, c ∈ A i
    · have hbig : (fun _ : Lattice d => c) ∈
          ⋂ i ∈ I, (fun s : SeedField d => s i) ⁻¹' A i := by simpa using hmem
      rw [Measure.dirac_apply_of_mem hbig]
      symm
      apply Finset.prod_eq_one
      intro i hi
      apply Measure.dirac_apply_of_mem
      exact hmem i hi
    · simp only [not_forall] at hmem
      obtain ⟨i,hi,hic⟩ := hmem
      have hbig : (fun _ : Lattice d => c) ∉
          ⋂ j ∈ I, (fun s : SeedField d => s j) ⁻¹' A j := by
        intro hh
        exact hic (by simpa using (mem_iInter.mp (mem_iInter.mp hh i) hi))
      have hs : MeasurableSet (⋂ i ∈ I, (fun s : SeedField d => s i) ⁻¹' A i) :=
        I.measurableSet_biInter fun i hi => (measurable_pi_apply i) (hA i hi)
      rw [Measure.dirac_apply' _ hs,indicator_of_notMem hbig]
      symm
      apply Finset.prod_eq_zero hi
      rw [Measure.dirac_apply' _ ((measurable_pi_apply i) (hA i hi))]
      apply indicator_of_notMem
      exact hic
  · intro i
    cases c <;> simp

theorem lss_top_domination (d : ℕ) (μ : Measure (SeedField d)) [IsProbabilityMeasure μ] :
    BernoulliDominated d μ 1 := by
  let y : SeedField d := fun _ => true
  let f : SeedField d → SeedField d × SeedField d := fun s => (s,y)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  refine ⟨Measure.dirac y,Measure.map f μ,lss_constBernoulli d true,
    Measure.isProbabilityMeasure_map hf.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hf]
    change Measure.map (fun _ : SeedField d => y) μ = Measure.dirac y
    simp [Measure.map_const]
  · rw [ae_map_iff hf.aemeasurable]
    · exact Filter.Eventually.of_forall (fun _ _ _ => rfl)
    · change MeasurableSet {xy : SeedField d × SeedField d | ∀ i : Lattice d,
          xy.1 i = true → xy.2 i = true}
      rw [show {xy : SeedField d × SeedField d | ∀ i : Lattice d,
          xy.1 i = true → xy.2 i = true} =
        ⋂ i : Lattice d, {xy | xy.1 i = true → xy.2 i = true} by ext; simp]
      exact MeasurableSet.iInter fun i =>
        (((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton _)).imp
          (((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton _))

theorem lss_zero_domination (d : ℕ) (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (h : MarginalBound d μ 0) : BernoulliDominated d μ 0 := by
  let y : SeedField d := fun _ => false
  let f : SeedField d → SeedField d × SeedField d := fun s => (s,y)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have he : ∀ᵐ s ∂μ, ∀ i : Lattice d, s i = false := by
    apply ae_all_iff.mpr
    intro i
    show μ ({s | s i = false}ᶜ) = 0
    have hi : μ {s | s i = true} = 0 := le_antisymm (by simpa using h i) zero_le
    have heq : ({s : SeedField d | s i = false}ᶜ) = {s | s i = true} := by
      ext s
      cases s i <;> simp_all
    rwa [heq]
  have hm : MeasurableSet {xy : SeedField d × SeedField d | seedSet xy.1 ⊆ seedSet xy.2} := by
    change MeasurableSet {xy : SeedField d × SeedField d | ∀ i : Lattice d,
      xy.1 i = true → xy.2 i = true}
    rw [show {xy : SeedField d × SeedField d | ∀ i : Lattice d,
        xy.1 i = true → xy.2 i = true} =
      ⋂ i : Lattice d, {xy | xy.1 i = true → xy.2 i = true} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      (((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton _)).imp
        (((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton _))
  refine ⟨Measure.dirac y,Measure.map f μ,lss_constBernoulli d false,
    Measure.isProbabilityMeasure_map hf.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hf]
    change Measure.map (fun _ : SeedField d => y) μ = Measure.dirac y
    simp [Measure.map_const]
  · apply (ae_map_iff hf.aemeasurable hm).mpr
    filter_upwards [he] with s hs j hj
    have c : s j = true := hj
    rw [hs j] at c
    contradiction

/-- The only two probabilistic leaves suffice for the original `ExternalLSS`
signature. The uniform function selection also handles zero, arbitrary
large epsilon, and the closed right-neighborhood requested by the project. -/
theorem lss_original_of_two_leaves (d k : ℕ)
    (hn : LSSFiniteNoiseLeaf d k) (hc : LSSSequentialCouplingLeaf d) :
    Nonempty (ExternalLSS d k) := by
  let U (ε : ℝ) : Set ℝ :=
    {p | 0 ≤ p ∧ p ≤ 1 ∧ ∀ (μ : Measure (SeedField d)) [IsProbabilityMeasure μ],
      KDependent d k μ → MarginalBound d μ ε → BernoulliDominated d μ p}
  have h1 (ε : ℝ) : (1:ℝ) ∈ U ε :=
    ⟨zero_le_one,le_rfl,fun μ _ _ _ => lss_top_domination d μ⟩
  have hb (ε : ℝ) : BddBelow (U ε) := ⟨0,fun _ hu => hu.1⟩
  have hSelect (ε : ℝ) (hε : 0 < ε) :
      ∃ p ∈ U ε, p < sInf (U ε) + ε :=
    exists_lt_of_csInf_lt ⟨1,h1 ε⟩ (lt_add_of_pos_right _ hε)
  let F (ε : ℝ) : ℝ := if hε : 0 < ε then (hSelect ε hε).choose else 0
  have hF (ε : ℝ) (hε : 0 < ε) : F ε ∈ U ε ∧ F ε < sInf (U ε)+ε := by
    simp only [F,dif_pos hε]
    exact (hSelect ε hε).choose_spec
  refine ⟨{
    f := F
    nonneg := fun ε hε => ?_
    le_one := fun ε hε => ?_
    small := ?_
    domination := ?_ }⟩
  · by_cases hp : 0 < ε
    · exact (hF ε hp).1.1
    · simp [F,hp]
  · by_cases hp : 0 < ε
    · exact (hF ε hp).1.2.1
    · simp [F,hp]
  · intro η hη
    let p := min (η/2) (1/2)
    have hp : 0 < p := lt_min (by positivity) (by norm_num)
    have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨δ,hδ,hnδ⟩ := hn p hp hp1
    refine ⟨min δ (η/2),lt_min hδ (by positivity),?_⟩
    intro ε hε hεδ
    by_cases he : 0 < ε
    · have hmem : p ∈ U ε := by
        refine ⟨hp.le,hp1.le,fun μ _ hdep hmar => ?_⟩
        obtain ⟨J⟩ := hnδ μ ε he (hεδ.trans (min_le_left _ _)) hdep hmar
        exact hc μ p hp hp1 J
      have hinf : sInf (U ε) ≤ p := csInf_le (hb ε) hmem
      have hnear := (hF ε he).2
      linarith [hεδ.trans (min_le_right δ (η/2)),min_le_left (η/2) (1/2)]
    · simpa [F,he] using hη.le
  · intro μ hμ ε hε hdep hmar
    by_cases hp : 0 < ε
    · exact (hF ε hp).1.2.2 μ hdep hmar
    · have hzero : ε = 0 := le_antisymm (le_of_not_gt hp) hε
      subst ε
      simpa [F] using lss_zero_domination d μ hmar

#print axioms lss_original_of_two_leaves
end SIR

