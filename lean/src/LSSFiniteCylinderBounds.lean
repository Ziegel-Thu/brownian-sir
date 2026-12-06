import LSSDecomposition

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lssCylinder_insert {d : ℕ} (i : Lattice d) (I : Finset (Lattice d))
    (b : Lattice d → Bool) :
    lssCylinder (insert i I) b = {s | s i = b i} ∩ lssCylinder I b := by
  ext s
  simp [lssCylinder]

theorem lss_bool_false_union_true {d : ℕ} (i : Lattice d) (C : Set (SeedField d)) :
    ({s | s i = false} ∩ C) ∪ ({s | s i = true} ∩ C) = C := by
  ext s
  cases he : s i <;> simp [he]

theorem lss_false_lower_of_true_upper {d : ℕ} (ν : Measure (SeedField d)) [IsFiniteMeasure ν]
    (i : Lattice d) (C : Set (SeedField d)) (hC : MeasurableSet C) (p : ℝ≥0∞)
    (h : ν ({s | s i = true} ∩ C) ≤ p * ν C) :
    (1-p)*ν C ≤ ν ({s | s i = false} ∩ C) := by
  have hd : Disjoint ({s : SeedField d | s i = false} ∩ C)
      ({s : SeedField d | s i = true} ∩ C) := by
    apply disjoint_left.mpr
    rintro s ⟨h0,_⟩ ⟨h1,_⟩
    exact Bool.false_ne_true (h0.symm.trans h1)
  have hm : MeasurableSet ({s : SeedField d | s i = true} ∩ C) :=
    ((measurable_pi_apply i : Measurable (fun s : SeedField d => s i)) (measurableSet_singleton true)).inter hC
  have hun := measure_union (μ := ν) hd hm
  rw [lss_bool_false_union_true] at hun
  rw [ENNReal.sub_mul (fun _ _ => measure_ne_top _ _),one_mul]
  exact tsub_le_iff_right.mpr (hun.le.trans (add_le_add_right h _))

def LSSConditionalBelowCard {d : ℕ} (ν : Measure (SeedField d)) (p : ℝ≥0∞) (n : ℕ) : Prop :=
  ∀ (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool),
    i ∉ I → I.card < n → ν ({s | s i = true} ∩ lssCylinder I b) ≤ p * ν (lssCylinder I b)

/-- The near-zero constraints can be appended one at a time, each
costing at most a factor `1-p`, using only strictly shorter cylinders. -/
theorem lss_add_zeros_lower {d : ℕ} (ν : Measure (SeedField d)) [IsFiniteMeasure ν] (p : ℝ≥0∞)
    (n : ℕ) (h : LSSConditionalBelowCard ν p n)
    (F Z : Finset (Lattice d)) (b : Lattice d → Bool)
    (hFZ : Disjoint F Z) (hz : ∀ i ∈ Z, b i = false)
    (hsize : (F ∪ Z).card ≤ n) :
    (1-p)^Z.card * ν (lssCylinder F b) ≤ ν (lssCylinder (F ∪ Z) b) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert i Z hi ih =>
    have hiF : i ∉ F := by
      intro him
      exact Finset.disjoint_left.mp hFZ him (Finset.mem_insert_self _ _)
    have hFZ' : Disjoint F Z :=
      hFZ.mono_right (Finset.subset_insert i Z)
    have hz' : ∀ j ∈ Z, b j = false := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hib : b i = false := hz i (Finset.mem_insert_self _ _)
    have heq : F ∪ insert i Z = insert i (F ∪ Z) := by ext x; simp
    have hin : i ∉ F ∪ Z := by simp [hiF,hi]
    rw [heq,Finset.card_insert_of_notMem hin] at hsize
    have hc : (F ∪ Z).card < n := by omega
    have hprev := ih hFZ' hz' hc.le
    have hnext := lss_false_lower_of_true_upper ν i (lssCylinder (F ∪ Z) b)
      (lssCylinder_measurable _ _) p (h i (F ∪ Z) b hin hc)
    rw [heq,lssCylinder_insert,hib,Finset.card_insert_of_notMem hi,pow_succ']
    rw [mul_assoc]
    exact (mul_le_mul_left' hprev _).trans hnext

#print axioms lss_false_lower_of_true_upper
#print axioms lss_add_zeros_lower
end SIR
