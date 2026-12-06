import DSLargeComponents

noncomputable section
open Classical Set MeasureTheory Filter
open scoped ENNReal Topology
namespace SIR

theorem ds_residual_window_measure {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (T : Finset (Lattice d)) (C : ℝ≥0∞) (ν : Measure (SeedField d))
    (n : ℕ) (w : ℝ≥0∞) (hT : (T.card : ℝ≥0∞) ≤ C)
    (h : ∀ x, ν (dsResidualEvent N n x) * C ≤ w) :
    ν (⋃ x ∈ T, dsResidualEvent N n x) ≤ w := by
  by_cases hZ : T.Nonempty
  · let F := T.image (fun y => ν (dsResidualEvent N n y))
    have hF : F.Nonempty := hZ.image _
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp (F.max'_mem hF)
    calc
      _ ≤ ∑ z ∈ T, ν (dsResidualEvent N n z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ T, ν (dsResidualEvent N n y) := Finset.sum_le_sum fun z hz =>
        (F.le_max' _ (Finset.mem_image_of_mem _ hz)).trans_eq he.symm
      _ = ν (dsResidualEvent N n y) * T.card := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ν (dsResidualEvent N n y) * C := mul_le_mul_right hT _
      _ ≤ w := h y
  · simp [Finset.not_nonempty_iff_eq_empty.mp hZ]

theorem ds_finite_filled_components_ae {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (r u : ℕ → ℕ)
    (hball : ∀ n z y, y ∈ A n z → dsL1 y z ≤ u n)
    (hdiam : ∀ S n x y, ExternalConnectedIn (dsFill (dsEngulfBefore N A S (n+1))) x y →
      dsL1 x y ≤ r n)
    (C : ℕ → ℝ≥0∞) (ν : Measure (SeedField d))
    (q : ℝ≥0∞) (hq : q ≤ (2 : ℝ≥0∞)⁻¹)
    (hcard : ∀ n (x : Lattice d), ((dsLatticeBox (r n+u n) x).card : ℝ≥0∞) ≤ C n)
    (htail : ∀ n x, ν (dsResidualEvent N n x) * C n ≤ q^(2^n)) :
    ∀ᵐ s ∂ν, FiniteNNComponents (dsFill (dsEngulf N A (seedSet s))) := by
  let B (s : SeedField d) := dsFill (dsEngulf N A (seedSet s))
  have hfinite (x : Lattice d) : ∀ᵐ s ∂ν, {y | ExternalConnectedIn (B s) x y}.Finite := by
    rw [ae_iff]
    let E := {s : SeedField d | ¬ {y | ExternalConnectedIn (B s) x y}.Finite}
    let U (n : ℕ) := ⋃ y ∈ dsLatticeBox (r n+u n) x, dsResidualEvent N n y
    change ν E = 0
    apply le_antisymm _ bot_le
    have ht (k : ℕ) : E ⊆ ⋃ m : ℕ, U (m+k) := by
      intro s hs
      obtain ⟨n,hkn,z,hz,hsz⟩ := ds_late_witness_of_infinite_component N A (seedSet s) r u hball
        (hdiam _) x hs k
      have hmem : s ∈ U n := mem_iUnion₂.mpr ⟨z,hz,hsz.1⟩
      exact mem_iUnion.mpr ⟨n-k,by simpa only [Nat.sub_add_cancel hkn.le] using hmem⟩
    have hU (n : ℕ) : ν (U n) ≤ q^(2^n) :=
      ds_residual_window_measure N _ (C n) ν n _ (hcard n x) (htail n)
    let b : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
    have hb : b < 1 := (ENNReal.inv_lt_one).mpr (by norm_num)
    have hpow (n : ℕ) : q^(2^n) ≤ b^n := by
      have hn : n ≤ 2^n := by
        have hn' (m : ℕ) : m+1 ≤ 2^m := by
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ]; omega
        exact (Nat.le_succ n).trans (hn' n)
      exact ((pow_le_pow_right_of_le_one' (hq.trans hb.le) hn).trans (pow_le_pow_left' hq n))
    have hver (k : ℕ) : ν E ≤ b^k * 2 := calc
      _ ≤ ν (⋃ m : ℕ, U (m+k)) := measure_mono (ht k)
      _ ≤ ∑' m : ℕ, ν (U (m+k)) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, b^k * b^m := ENNReal.tsum_le_tsum (fun m => by
        rw [← pow_add,add_comm k m]
        exact (hU _).trans (hpow _))
      _ = _ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    have hlim : Tendsto (fun k : ℕ => b^k * (2:ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb) (Or.inr (by simp : (2:ℝ≥0∞) ≠ ∞)))
    exact ge_of_tendsto' hlim hver
  filter_upwards [ae_all_iff.mpr hfinite] with s hs
  exact fun x _ => hs x

#print axioms ds_finite_filled_components_ae
end SIR
