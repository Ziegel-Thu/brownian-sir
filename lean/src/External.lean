import ExternalLSS
import DSFullProof

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR
attribute [local instance] Classical.propDecidable

/-- Dauvergne–Sly encapsulation, now proved at the unchanged public interface. -/
theorem dauvergne_sly_encapsulation (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (ExternalEncapsulation d) :=
  dauvergne_sly_encapsulation_verified d hd

/-- One opaque choice seals constants, event, region and their specifications
TOGETHER. Real-valued names below are projections of this opaque package: they
do not expose a numerical construction. Making each projection independently
opaque would lose its definitional link to the bundled proofs and would require
additional specification axioms. This bundled design adds no such axioms. -/
opaque externalEncapsulation (d : ℕ) (hd : 2 ≤ d) : ExternalEncapsulation d :=
  Classical.choice (dauvergne_sly_encapsulation d hd)

def kappa_d (d : ℕ) (hd : 2 ≤ d) : ℝ := (externalEncapsulation d hd).kappa
def p_d (d : ℕ) (hd : 2 ≤ d) : ℝ := (externalEncapsulation d hd).threshold
def C_d (d : ℕ) (hd : 2 ≤ d) : ℝ := (externalEncapsulation d hd).constant

/-- A measurable event on seed fields alone. Pull back along a random seed field
to use it on another probability space. -/
def Eencap (d : ℕ) (hd : 2 ≤ d) : Set (SeedField d) :=
  (externalEncapsulation d hd).event

def encapRegion (d : ℕ) (hd : 2 ≤ d) (s : SeedField d) : Set (Lattice d) :=
  (externalEncapsulation d hd).region s

theorem kappa_d_gt_one (d : ℕ) (hd : 2 ≤ d) : 1 < kappa_d d hd :=
  (externalEncapsulation d hd).kappa_gt_one

theorem p_d_pos (d : ℕ) (hd : 2 ≤ d) : 0 < p_d d hd :=
  (externalEncapsulation d hd).threshold_pos

theorem p_d_le_one (d : ℕ) (hd : 2 ≤ d) : p_d d hd ≤ 1 :=
  (externalEncapsulation d hd).threshold_le_one

theorem C_d_pos (d : ℕ) (hd : 2 ≤ d) : 0 < C_d d hd :=
  (externalEncapsulation d hd).constant_pos

theorem Eencap_measurable (d : ℕ) (hd : 2 ≤ d) : MeasurableSet (Eencap d hd) :=
  (externalEncapsulation d hd).event_measurable

theorem Eencap_finite_components (d : ℕ) (hd : 2 ≤ d)
    (s : SeedField d) (hs : s ∈ Eencap d hd) :
    FiniteNNComponents (encapRegion d hd s) :=
  (externalEncapsulation d hd).finite_components s hs

theorem Eencap_blue_contained (d : ℕ) (hd : 2 ≤ d)
    (s : SeedField d) (hs : s ∈ Eencap d hd) (h : ExternalSSPInput d)
    (ha : ExternalSSPAdmissible (kappa_d d hd) (seedSet s) h) :
    h.everBlue ⊆ encapRegion d hd s :=
  (externalEncapsulation d hd).blue_contained s hs h ha

theorem Eencap_probability_lower (d : ℕ) (hd : 2 ≤ d)
    (μ : Measure (SeedField d)) [IsProbabilityMeasure μ] (p : ℝ)
    (hp : 0 ≤ p) (hpd : p ≤ p_d d hd) (hdom : BernoulliDominated d μ p) :
    ENNReal.ofReal (1 - C_d d hd * p) ≤ μ (Eencap d hd) :=
  (externalEncapsulation d hd).probability_lower μ p hp hpd hdom

/-- An explicit target for the dominating Bernoulli parameter. -/
def encapTarget (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  min (p_d d hd) (1 / (2 * C_d d hd))

theorem encapTarget_pos (d : ℕ) (hd : 2 ≤ d) : 0 < encapTarget d hd := by
  exact lt_min (p_d_pos d hd) (div_pos zero_lt_one (by linarith [C_d_pos d hd]))

/-- Positive tolerance selected from the LSS right-limit for this particular
(d,k). Neither dimension nor the dependence range is suppressed. -/
def eps_star (d k : ℕ) (hd : 2 ≤ d) : ℝ :=
  Classical.choose (f_k_small d k (encapTarget d hd) (encapTarget_pos d hd))

theorem eps_star_pos (d k : ℕ) (hd : 2 ≤ d) : 0 < eps_star d k hd :=
  (Classical.choose_spec
    (f_k_small d k (encapTarget d hd) (encapTarget_pos d hd))).1

theorem eps_star_spec (d k : ℕ) (hd : 2 ≤ d) (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ eps_star d k hd) :
    f_k d k ε ≤ p_d d hd ∧ C_d d hd * f_k d k ε ≤ 1 / 2 := by
  have h := (Classical.choose_spec
    (f_k_small d k (encapTarget d hd) (encapTarget_pos d hd))).2 ε hε hsmall
  have h₁ : f_k d k ε ≤ p_d d hd := le_trans h (min_le_left _ _)
  have h₂ : f_k d k ε ≤ 1 / (2 * C_d d hd) := le_trans h (min_le_right _ _)
  have hC := C_d_pos d hd
  have hmul : f_k d k ε * (2 * C_d d hd) ≤ 1 :=
    (le_div_iff₀ (show 0 < 2 * C_d d hd by linarith)).mp h₂
  exact ⟨h₁, by nlinarith⟩

/-- R1 (2.1), callable at every fixed finite dependence range. This is derived
from the two published interfaces, not a third external axiom. -/
theorem Eencap_half (d k : ℕ) (hd : 2 ≤ d)
    (μ : Measure (SeedField d)) [IsProbabilityMeasure μ] (ε : ℝ)
    (hε : 0 ≤ ε) (hsmall : ε ≤ eps_star d k hd)
    (hk : KDependent d k μ) (hm : MarginalBound d μ ε) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ μ (Eencap d hd) := by
  obtain ⟨hp, hCp⟩ := eps_star_spec d k hd ε hε hsmall
  have hprob := Eencap_probability_lower d hd μ (f_k d k ε)
    (f_k_nonneg d k ε hε) hp (LSS d k μ ε hε hk hm)
  exact le_trans (ENNReal.ofReal_le_ofReal (by linarith :
    (1 / 2 : ℝ) ≤ 1 - C_d d hd * f_k d k ε)) hprob

end SIR

-- Trust-boundary audit emitted by the authorized `lake build External`.
#print axioms SIR.kappa_d_gt_one
#print axioms SIR.p_d_pos
#print axioms SIR.C_d_pos
#print axioms SIR.Eencap_finite_components
#print axioms SIR.Eencap_blue_contained
#print axioms SIR.Eencap_probability_lower
#print axioms SIR.LSS
#print axioms SIR.f_k_tendsto_zero
#print axioms SIR.eps_star_pos
#print axioms SIR.Eencap_half
