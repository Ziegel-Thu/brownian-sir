import LSSSequentialReduction

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lss_bool_sets (A : Set Bool) : A = ∅ ∨ A = univ ∨ A = {true} ∨ A = {false} := by
  by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
  · right; left; ext b; cases b <;> simp_all
  · right; right; left; ext b; cases b <;> simp_all
  · right; right; right; ext b; cases b <;> simp_all
  · left; ext b; cases b <;> simp_all

theorem lss_rankStep_true {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    {p : ℝ} (h : LSSRankStep ν p) (i : Lattice d) :
    ν (lssSiteTrue i) = ENNReal.ofReal p := by
  have hh := h i ∅ (Finset.empty_subset _) (fun _ => univ)
  rw [show lssAllowed ∅ (fun _ : Lattice d => (univ : Set Bool)) = univ by ext; simp [lssAllowed],
    inter_univ,measure_univ,mul_one] at hh
  exact hh

theorem lss_rankStep_set {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    {p : ℝ} (h : LSSRankStep ν p) (i : Lattice d)
    (I : Finset (Lattice d)) (hI : I ⊆ lssPast i) (b : Lattice d → Set Bool) (A : Set Bool) :
    ν (((fun s : SeedField d => s i) ⁻¹' A) ∩ lssAllowed I b) =
      ν ((fun s : SeedField d => s i) ⁻¹' A) * ν (lssAllowed I b) := by
  rcases lss_bool_sets A with rfl | rfl | rfl | rfl
  · simp
  · rw [preimage_univ,univ_inter,measure_univ,one_mul]
  · change ν (lssSiteTrue i ∩ lssAllowed I b) = ν (lssSiteTrue i) * ν (lssAllowed I b)
    exact (h i I hI b).trans (by rw [lss_rankStep_true ν h i])
  · let U := lssSiteTrue i
    let B := lssAllowed I b
    change ν ((fun s : SeedField d => s i) ⁻¹' {false} ∩ B) = _
    have he : (fun s : SeedField d => s i) ⁻¹' {false} = Uᶜ := by
      ext s
      cases hi : s i <;> simp [U,lssSiteTrue,hi]
    rw [he]
    have hU : MeasurableSet U := lssSiteTrue_measurable i
    have hB : MeasurableSet B := lssAllowed_measurable I b
    have he' : Uᶜ ∩ B = B \ (U ∩ B) := by ext s; simp; tauto
    rw [he',measure_sdiff inter_subset_right (hU.inter hB).nullMeasurableSet (measure_ne_top ν _),
      measure_compl hU (measure_ne_top ν _)]
    rw [measure_univ]
    change ν B - ν (U ∩ B) = (1 - ν U) * ν B
    rw [h i I hI b,lss_rankStep_true ν h i,ENNReal.sub_mul,one_mul]
    exact fun _ _ => measure_ne_top ν _

theorem lss_rankStep_indep {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    {p : ℝ} (h : LSSRankStep ν p) :
    iIndepFun (fun i (s : SeedField d) => s i) ν := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro I A hA
  clear hA
  have hm (J : Finset (Lattice d)) :
      (⋂ i ∈ J, (fun s : SeedField d => s i) ⁻¹' A i) = lssAllowed J A := by
    ext s; simp [lssAllowed]
  rw [hm]
  induction I using Finset.strongInductionOn
  rename_i I IH
  by_cases hE : I.Nonempty
  · let i := (I.image lssRank).max' (hE.image _)
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hE.image lssRank))
    change lssRank j = i at hji
    have hs : I.erase j ⊂ I := Finset.erase_ssubset hj
    have hle : I.erase j ⊆ lssPast j := by
      intro k hk
      rw [lss_mem_past,hji]
      apply lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hk)))
      exact fun he => (Finset.ne_of_mem_erase hk) (lssRank_injective d (he.trans hji.symm))
    have hsplit : lssAllowed I A = ((fun s : SeedField d => s j) ⁻¹' A j) ∩ lssAllowed (I.erase j) A := by
      conv_lhs => rw [← Finset.insert_erase hj]
      ext s; simp [lssAllowed]
    rw [hsplit,lss_rankStep_set ν h j _ hle, IH _ hs]
    exact Finset.mul_prod_erase I (fun i : Lattice d => ν ((fun s : SeedField d => s i) ⁻¹' A i)) hj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
    simp [show lssAllowed ∅ A = univ by ext; simp [lssAllowed]]

theorem lss_rankStep_bernoulli {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (h : LSSRankStep ν p) :
    BernoulliSites d p ν :=
  ⟨inferInstance,hp.le,hp1.le,lss_rankStep_indep ν h,lss_rankStep_true ν h⟩

#print axioms lss_rankStep_bernoulli
end SIR
