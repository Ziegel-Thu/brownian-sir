import LSSFiniteNoiseProof
import LSSSequentialMasks
import LSSSequentialRectangles

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lss_keyed_triangular {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (hu : LSSFiniteConditionalUpper d ν p) :
    LSSTriangularEnlargement ν p := by
  let r (j : lssKey d) : unitInterval :=
    (lss_calibration_exists ν p hp.le hp1 hu j.1 j.2).choose
  have hc (i : Lattice d) (a : lssPastField i) :=
    (lss_calibration_exists ν p hp.le hp1 hu i a).choose_spec
  let ρ := lssKeyLaw r
  let κ := ν.prod ρ
  refine ⟨lssKeyField d,inferInstance,ρ,inferInstance,lssKeyLift,lssKeyLift_measurable d,
    lssKeyLift_above,?_⟩
  intro i I hI b
  rw [Measure.map_apply (lssKeyLift_measurable d)
      ((lssSiteTrue_measurable _).inter (lssAllowed_measurable _ _)),
    Measure.map_apply (lssKeyLift_measurable d) (lssAllowed_measurable _ _)]
  rw [lss_prefix_partition_measure κ i
      ((lssKeyLift_measurable d) ((lssSiteTrue_measurable _).inter (lssAllowed_measurable _ _))),
    lss_prefix_partition_measure κ i ((lssKeyLift_measurable d) (lssAllowed_measurable _ _)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact lss_keyed_on_prefix ν r p i a I hI b (hc i a)

theorem lss_actual_sequential (d : ℕ) : LSSSequentialCouplingLeaf d :=
  lss_seq_of_triangular_and_masks d lss_keyed_triangular lss_rankStep_bernoulli

theorem lss_actual_external (d k : ℕ) : Nonempty (ExternalLSS d k) :=
  lss_original_of_two_leaves d k (lss_actual_finiteNoise d k) (lss_actual_sequential d)

#print axioms lss_keyed_triangular
#print axioms lss_actual_sequential
#print axioms lss_actual_external
end SIR
