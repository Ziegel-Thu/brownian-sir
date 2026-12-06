import LSSProof

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR
attribute [local instance] Classical.propDecidable

/-- LSS finite-range domination, proved from the low-density noise bound and
the sequential monotone coupling. The original external signature is unchanged. -/
theorem liggett_schonmann_stacey (d k : ℕ) : Nonempty (ExternalLSS d k) :=
  lss_actual_external d k

def externalLSS (d k : ℕ) : ExternalLSS d k :=
  Classical.choice (liggett_schonmann_stacey d k)

def f_k (d k : ℕ) (ε : ℝ) : ℝ := (externalLSS d k).f ε

theorem f_k_nonneg (d k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) : 0 ≤ f_k d k ε :=
  (externalLSS d k).nonneg ε hε

theorem f_k_le_one (d k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) : f_k d k ε ≤ 1 :=
  (externalLSS d k).le_one ε hε

theorem f_k_small (d k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → f_k d k ε ≤ η :=
  (externalLSS d k).small η hη

/-- The usual filter formulation of the right-limit required in R1 §2. -/
theorem f_k_tendsto_zero (d k : ℕ) :
    Filter.Tendsto (f_k d k) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ := f_k_small d k (η / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hdist
  have hεpos : 0 < ε := hε
  have hεδ : ε ≤ δ := le_of_lt (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hεpos] using hdist)
  have hf := hbound ε (le_of_lt hεpos) hεδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (f_k_nonneg d k ε (le_of_lt hεpos))]
  linarith

theorem LSS (d k : ℕ) (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 ≤ ε) (hk : KDependent d k μ)
    (hm : MarginalBound d μ ε) : BernoulliDominated d μ (f_k d k ε) :=
  (externalLSS d k).domination μ ε hε hk hm

end SIR
