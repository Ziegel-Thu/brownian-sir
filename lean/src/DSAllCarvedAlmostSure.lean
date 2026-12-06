import DSResidualRate
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace SIR

theorem ds_residual_vanishes_ae {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (ν : Measure (SeedField d)) (q : ℝ≥0∞) (hq : q < 1)
    (htail : ∀ n x, ν (dsResidualEvent N n x) ≤ q^(2^n)) :
    ∀ᵐ s ∂ν, DSAllCarved N (seedSet s) := by
  have hm (x : Lattice d) : ν (⋂ n, dsResidualEvent N n x) = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro n
    exact (measure_mono (iInter_subset _ n)).trans ((htail n x).trans
      (pow_le_pow_right_of_le_one' hq.le (by
        have h (k : ℕ) : k + 1 ≤ 2^k := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ]; omega
        exact (Nat.le_succ n).trans (h n))))
  have hea (x : Lattice d) : ∀ᵐ s ∂ν, ∃ n, s ∉ dsResidualEvent N n x := by
    rw [ae_iff]
    simpa only [not_exists,not_not,show {s | ∀ n, s ∈ dsResidualEvent N n x} =
      ⋂ n, dsResidualEvent N n x by ext s; simp] using hm x
  filter_upwards [ae_all_iff.mpr hea] with s hs
  exact fun x _ => hs x

#print axioms ds_residual_vanishes_ae
end SIR
