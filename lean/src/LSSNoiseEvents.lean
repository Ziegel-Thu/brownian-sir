import LSSNoiseProduct

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lss_noise_mask_factor {d : ℕ} (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (p : unitInterval) (I J : Finset (Lattice d)) (hIJ : Disjoint I J) (b : Lattice d → Bool) :
    let ν := lssBernoulliProduct d p
    (μ.prod ν) ((Prod.snd ⁻¹' lssAllowed I (fun _ => {true})) ∩ lssNoiseCylinder J b) =
      ENNReal.ofReal p.val ^ I.card * (μ.prod ν) (lssNoiseCylinder J b) := by
  dsimp only
  let ν := lssBernoulliProduct d p
  let A := lssAllowed I (fun _ => {true})
  let C := lssNoiseCylinder J b
  have hA := lssAllowed_measurable I (fun _ => ({true} : Set Bool))
  have hC := lssNoiseCylinder_measurable J b
  rw [Measure.prod_apply ((measurable_snd hA).inter hC),Measure.prod_apply hC,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hC)]
  apply lintegral_congr
  intro x
  have he : (fun w : SeedField d => (x,w)) ⁻¹' (Prod.snd ⁻¹' A ∩ C) =
      A ∩ (fun w : SeedField d => (x,w)) ⁻¹' C := rfl
  rw [he,lssNoiseCylinder_noise_section]
  rw [lss_iid_masks ν (lssBernoulliProduct_indep d p) I J hIJ]
  rw [lssBernoulliProduct_all_true p I]

theorem lss_original_far_factor {d k : ℕ} (μ : Measure (SeedField d))
    [IsProbabilityMeasure μ] (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (hd : KDependent d k μ) (i : Lattice d) (F : Finset (Lattice d))
    (hF : ∀ j ∈ F, j ∉ lssBox k i) (b : Lattice d → Bool) :
    (μ.prod ν) (Prod.fst ⁻¹' lssSiteTrue i ∩ lssNoiseCylinder F b) =
      μ (lssSiteTrue i) * (μ.prod ν) (lssNoiseCylinder F b) := by
  let I : Finset (Lattice d) := {i}
  have hsep : ExternalSeparated d k (↑I : Set (Lattice d)) (↑F : Set (Lattice d)) := by
    have h := lss_far_separated (k := k) (i := i) (F := ↑F) hF
    simpa [I] using h
  have hdep := hd (↑I : Set (Lattice d)) (↑F : Set (Lattice d)) hsep
  let C := lssNoiseCylinder F b
  have hC := lssNoiseCylinder_measurable F b
  have hT := lssSiteTrue_measurable i
  rw [Measure.prod_apply_symm ((measurable_fst hT).inter hC),Measure.prod_apply_symm hC,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hC)]
  apply lintegral_congr
  intro w
  have he : (fun x : SeedField d => (x,w)) ⁻¹' (Prod.fst ⁻¹' lssSiteTrue i ∩ C) =
      lssSiteTrue i ∩ (fun x : SeedField d => (x,w)) ⁻¹' C := rfl
  rw [he,lssNoiseCylinder_field_section]
  have h := lss_restrict_independent_masks μ I F hdep (fun _ => {true})
    (fun j => {s | (s || w j) = b j})
  change μ (lssAllowed {i} _ ∩ _) = μ (lssAllowed {i} _) * _ at h
  rw [lssAllowed_singleton_true] at h
  exact h

theorem lss_sprinkled_denominator {d : ℕ} (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (p : unitInterval) (k : ℕ) (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool) :
    let P := μ.prod (lssBernoulliProduct d p)
    ENNReal.ofReal p.val ^ (lssNearOnes k i I b).card *
      P (lssNoiseCylinder (lssFar k i I ∪ lssNearZeros k i I b) b) ≤ P (lssNoiseCylinder I b) := by
  dsimp only
  let B := lssNearOnes k i I b
  let J := lssFar k i I ∪ lssNearZeros k i I b
  have hBJ : Disjoint B J := by
    apply Finset.disjoint_left.mpr
    intro j hjB hjJ
    obtain ⟨_,hjB,hb⟩ := Finset.mem_filter.mp hjB
    rcases Finset.mem_union.mp hjJ with hjF | hjZ
    · exact (Finset.mem_filter.mp hjF).2 hjB
    · have hz := (Finset.mem_filter.mp hjZ).2.2
      rw [hb] at hz
      cases hz
  rw [← lss_noise_mask_factor μ p B J hBJ b]
  apply measure_mono
  rintro ⟨x,w⟩ ⟨hw,hJ⟩
  intro j hj
  by_cases hn : j ∈ lssBox k i
  · cases hb : b j with
    | false =>
      simpa only [hb] using hJ j (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,hn,hb⟩)))
    | true =>
      have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hj,hn,hb⟩
      have hwt : w j = true := hw j hjB
      change (x j || w j) = true
      simp [hwt]
  · exact hJ j (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj,hn⟩)))

theorem lss_sprinkled_numerator {d : ℕ} (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (p : unitInterval) (k : ℕ) (ε : ℝ) (hdep : KDependent d k μ) (hm : MarginalBound d μ ε)
    (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool) (hi : i ∉ I) :
    let P := μ.prod (lssBernoulliProduct d p)
    P (lssPlusNoise ⁻¹' lssSiteTrue i ∩ lssNoiseCylinder I b) ≤
      ENNReal.ofReal ε * P (lssNoiseCylinder (lssFar k i I) b) +
      ENNReal.ofReal p.val * P (lssNoiseCylinder I b) := by
  dsimp only
  let ν := lssBernoulliProduct d p
  let P := μ.prod ν
  let C := lssNoiseCylinder I b
  let A := Prod.fst ⁻¹' lssSiteTrue i ∩ lssNoiseCylinder (lssFar k i I) b
  let B := Prod.snd ⁻¹' lssSiteTrue i ∩ C
  have hcover : lssPlusNoise ⁻¹' lssSiteTrue i ∩ C ⊆ A ∪ B := by
    rintro ⟨x,w⟩ ⟨hx,hw⟩
    have ht : (x i || w i) = true := hx
    have hor : x i = true ∨ w i = true := by simpa using ht
    rcases hor with ht | ht
    · left
      refine ⟨ht,?_⟩
      intro j hj
      exact hw j ((Finset.mem_filter.mp hj).1)
    · exact Or.inr ⟨ht,hw⟩
  have hF : ∀ j ∈ lssFar k i I, j ∉ lssBox k i := fun j hj => (Finset.mem_filter.mp hj).2
  have ha : P A = μ (lssSiteTrue i) * P (lssNoiseCylinder (lssFar k i I) b) :=
    lss_original_far_factor μ ν hdep i (lssFar k i I) hF b
  have hb : P B = ENNReal.ofReal p.val * P C := by
    have hdisj : Disjoint ({i}:Finset (Lattice d)) I := Finset.disjoint_singleton_left.mpr hi
    have h := lss_noise_mask_factor μ p {i} I hdisj b
    rw [lssAllowed_singleton_true,Finset.card_singleton,pow_one] at h
    exact h
  calc
    _ ≤ P (A ∪ B) := measure_mono hcover
    _ ≤ P A + P B := measure_union_le _ _
    _ ≤ _ := by rw [ha,hb]; exact add_le_add (mul_le_mul_right' (hm i) _) le_rfl

#print axioms lss_sprinkled_denominator
#print axioms lss_sprinkled_numerator
end SIR
