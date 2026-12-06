import DSMacroGateGeometry

noncomputable section
open Classical Set
namespace SIR

/-- Elementary product bound: (1 - sum defects) times the product of
(1 + defects) is at most one. This is useful before division and requires
no analytic or infinite-product library. -/
theorem ds_product_distortion {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i) (hs : (∑ i ∈ s, e i) ≤ 1) :
    (1 - ∑ i ∈ s, e i) * ∏ i ∈ s, (1+e i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    rw [Finset.prod_insert ha]
    have ha0 := he a (Finset.mem_insert_self _ _)
    have he' : ∀ i ∈ s, 0 ≤ e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg he'
    have hsum1 : (∑ i ∈ s, e i) ≤ 1 := by linarith
    have hp : 0 ≤ ∏ i ∈ s, (1+e i) := Finset.prod_nonneg fun i hi => by linarith [he' i hi]
    have ht : (1-(e a+∑ i ∈ s, e i))*(1+e a) ≤ 1-∑ i ∈ s, e i := by
      nlinarith [mul_nonneg ha0 hsum0, sq_nonneg (e a)]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hp).trans (ih he' hsum1)

theorem ds_product_distortion_two {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i) (hs : (∑ i ∈ s, e i) ≤ 1/2) :
    (∏ i ∈ s, (1+e i)) ≤ 2 := by
  have hp : 0 ≤ ∏ i ∈ s, (1+e i) := Finset.prod_nonneg fun i hi => by linarith [he i hi]
  have ht := ds_product_distortion s e he (by linarith)
  have huv : (1/2 : ℝ) * ∏ i ∈ s, (1+e i) ≤
      (1 - ∑ i ∈ s, e i) * ∏ i ∈ s, (1+e i) :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  linarith

theorem ds_product_retention_half {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i) (hs : (∑ i ∈ s, e i) ≤ 1/2) :
    (1/2:ℝ) ≤ ∏ i ∈ s, (1-e i) := by
  have main : 1-∑ i ∈ s,e i ≤ ∏ i ∈ s,(1-e i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at hs ⊢
      rw [Finset.prod_insert ha]
      have ha0 := he a (Finset.mem_insert_self _ _)
      have he' : ∀ i ∈ s, 0 ≤ e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
      have hs0 := Finset.sum_nonneg he'
      have hs' : (∑ i ∈ s,e i) ≤ 1/2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left (ih he' hs') (show 0 ≤ 1-e a by linarith)
      have hh := mul_nonneg ha0 hs0
      nlinarith
  linarith

#print axioms ds_product_distortion_two
#print axioms ds_product_retention_half
end SIR
