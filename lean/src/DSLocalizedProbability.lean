import DSFillContinuity
import DSAllCarvedAlmostSure

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

/-- The random part of the origin-exclusion bound. The only geometric input
is a preserving-scale witness, in bounded finite search windows, for every
configuration in the bad event. -/
theorem ds_localized_bad_measure {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (T : ℕ → Finset (Lattice d)) (C : ℕ → ℝ≥0∞)
    (ν : Measure (SeedField d)) (q : ℝ≥0∞) (hq : q ≤ (2:ℝ≥0∞)⁻¹)
    (hcard : ∀ n, ((T n).card : ℝ≥0∞) ≤ C n)
    (htail : ∀ n x, ν (dsResidualEvent N n x) * C n ≤ q^(2^n))
    (B : Set (SeedField d))
    (hloc : ∀ s ∈ B, ∃ n x, x ∈ T n ∧ x ∈ dsLayer N (seedSet s) n) :
    ν B ≤ 2*q := by
  let E (n : ℕ) (x : Lattice d) := dsResidualEvent N n x
  let U (n : ℕ) := ⋃ x ∈ T n, E n x
  have hsub : B ⊆ ⋃ n, U n := by
    intro s hs
    obtain ⟨n,x,hx,hR⟩ := hloc s hs
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨x,hx,hR.1⟩⟩
  have hU (n : ℕ) : ν (U n) ≤ q^(2^n) := by
    by_cases hZ : (T n).Nonempty
    ·
      -- The maximum below is of probabilities, not lattice points.
      let F := (T n).image (fun y => ν (E n y))
      have hF : F.Nonempty := hZ.image _
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (F.max'_mem hF)
      have hB (z : Lattice d) (hz : z ∈ T n) : ν (E n z) ≤ ν (E n y) :=
        (F.le_max' _ (Finset.mem_image_of_mem _ hz)).trans_eq he.symm
      calc
        _ ≤ ∑ z ∈ T n, ν (E n z) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _z ∈ T n, ν (E n y) := Finset.sum_le_sum hB
        _ = ν (E n y) * (T n).card := by simp [nsmul_eq_mul,mul_comm]
        _ ≤ ν (E n y) * C n := mul_le_mul_left' (hcard n) _
        _ ≤ q^(2^n) := htail n y
    · have he := Finset.not_nonempty_iff_eq_empty.mp hZ
      simp [U,he]
  have hexp (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  calc
    ν B ≤ ν (⋃ n, U n) := measure_mono hsub
    _ ≤ ∑' n, ν (U n) := measure_iUnion_le _
    _ ≤ ∑' n, q * ((2 : ℝ≥0∞)⁻¹)^n := ENNReal.tsum_le_tsum (fun n => by
      apply (hU n).trans
      calc
        q^(2^n) ≤ q^(n+1) := pow_le_pow_right_of_le_one' (hq.trans hhalf) (hexp n)
        _ = q * q^n := pow_succ' _ _
        _ ≤ q * ((2 : ℝ≥0∞)⁻¹)^n := mul_le_mul_left' (pow_le_pow_left' hq _) _)
    _ = 2*q := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_comm]

theorem ds_localized_good_measure {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (T : ℕ → Finset (Lattice d)) (C : ℕ → ℝ≥0∞)
    (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (q : ℝ≥0∞) (hq : q ≤ (2:ℝ≥0∞)⁻¹)
    (hcard : ∀ n, ((T n).card : ℝ≥0∞) ≤ C n)
    (htail : ∀ n x, ν (dsResidualEvent N n x) * C n ≤ q^(2^n))
    (B : Set (SeedField d)) (hB : MeasurableSet B)
    (hloc : ∀ s ∈ B, ∃ n x, x ∈ T n ∧ x ∈ dsLayer N (seedSet s) n) :
    1 - 2*q ≤ ν Bᶜ := by
  rw [measure_compl hB (measure_ne_top _ _),measure_univ]
  exact tsub_le_tsub_left (ds_localized_bad_measure N T C ν q hq hcard htail B hloc) _

#print axioms ds_localized_bad_measure
#print axioms ds_localized_good_measure
end SIR
