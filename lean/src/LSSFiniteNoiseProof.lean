import LSSNoiseEvents

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lss_actual_finiteNoise (d k : ℕ) : LSSFiniteNoiseLeaf d k := by
  intro p hp hp1
  let r : ℝ := p/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : r ≤ p := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := hrp.trans hp1.le
  let q : unitInterval := ⟨r,hr.le,hr1⟩
  let m := (2*k+1)^d
  let δ : ℝ := (p-r) * (r*(1-p))^m
  have hpr : 0 < p-r := by dsimp [r]; linarith
  have hδ : 0 < δ := mul_pos hpr (pow_pos (mul_pos hr (sub_pos.mpr hp1)) _)
  refine ⟨δ,hδ,?_⟩
  intro μ hμ ε hε hεδ hdep hmar
  let P := μ.prod (lssBernoulliProduct d q)
  let f (xy : SeedField d × SeedField d) := (xy.1,lssPlusNoise xy)
  let J := Measure.map f P
  have hf : Measurable f := measurable_fst.prodMk (lssPlusNoise_measurable d)
  have hJ : IsProbabilityMeasure J := Measure.isProbabilityMeasure_map hf.aemeasurable
  let V := Measure.map lssPlusNoise P
  letI : IsProbabilityMeasure V := Measure.isProbabilityMeasure_map (lssPlusNoise_measurable d).aemeasurable
  have hV : Measure.map Prod.snd J = V := Measure.map_map measurable_snd hf
  refine ⟨{ joint := J, prob := hJ, original := ?_, below := ?_,uniform := ?_ }⟩
  · change Measure.map Prod.fst J = μ
    rw [Measure.map_map measurable_fst hf]
    change Measure.map Prod.fst P = μ
    simp [P]
  · have hmeas : MeasurableSet {xy : SeedField d × SeedField d | seedSet xy.1 ⊆ seedSet xy.2} := by
      have heq : {xy : SeedField d × SeedField d | seedSet xy.1 ⊆ seedSet xy.2} =
          ⋂ i : Lattice d, {xy | xy.1 i = true → xy.2 i = true} := by ext; simp [seedSet]
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        ((lssSiteTrue_measurable i).preimage measurable_fst).imp
          ((lssSiteTrue_measurable i).preimage measurable_snd)
    apply (ae_map_iff hf.aemeasurable hmeas).mpr
    filter_upwards with xy i hi
    have ht : xy.1 i = true := hi
    change (xy.1 i || xy.2 i) = true
    simp [ht]
  · rw [hV]
    have hEst : LSSNoiseCylinderEstimates V k (ENNReal.ofReal r) (ENNReal.ofReal ε) := by
      intro i I b hi
      have h₁ := lss_sprinkled_numerator μ q k ε hdep hmar i I b hi
      have h₂ := lss_sprinkled_denominator μ q k i I b
      have hmap (K : Finset (Lattice d)) : V (lssCylinder K b) = P (lssNoiseCylinder K b) :=
        Measure.map_apply (lssPlusNoise_measurable d) (lssCylinder_measurable K b)
      constructor
      · change V (lssSiteTrue i ∩ lssCylinder I b) ≤ _
        have hh : V (lssSiteTrue i ∩ lssCylinder I b) =
            P (lssPlusNoise ⁻¹' lssSiteTrue i ∩ lssNoiseCylinder I b) := by
          rw [Measure.map_apply (lssPlusNoise_measurable d)
            ((lssSiteTrue_measurable i).inter (lssCylinder_measurable I b))]
          rfl
        rw [hh,hmap,hmap]
        exact h₁
      · rw [hmap,hmap]
        exact h₂
    have hδBudget : ENNReal.ofReal ε ≤
        (ENNReal.ofReal p - ENNReal.ofReal r) *
          (ENNReal.ofReal r * (1 - ENNReal.ofReal p))^m := by
      have hδeq : ENNReal.ofReal δ = (ENNReal.ofReal p - ENNReal.ofReal r) *
          (ENNReal.ofReal r * (1 - ENNReal.ofReal p))^m := by
        unfold δ
        rw [ENNReal.ofReal_mul hpr.le, ENNReal.ofReal_sub p hr.le,
          ENNReal.ofReal_pow (by positivity : 0 ≤ r*(1-p)),
          ENNReal.ofReal_mul hr.le, ENNReal.ofReal_sub 1 hp.le, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_ofReal hεδ).trans_eq hδeq
    exact lss_finiteConditionalUpper_of_noise_estimates V k _ _ _
      (ENNReal.ofReal_le_ofReal hrp) (by simpa using ENNReal.ofReal_le_ofReal hp1.le)
      ENNReal.ofReal_ne_top hδBudget hEst

#print axioms lss_actual_finiteNoise
end SIR
