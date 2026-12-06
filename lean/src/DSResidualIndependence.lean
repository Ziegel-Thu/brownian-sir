import DSMultiscaleAssembly

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def dsSupport {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d)) :
    ℕ → Lattice d → Finset (Lattice d)
  | 0,x => {x}
  | n+1,x => dsSupport N n x ∪ (N n x).biUnion (dsSupport N n)

theorem ds_residual_supported {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d) (s t : SeedField d)
    (h : EqOn s t (dsSupport N n x : Set (Lattice d))) :
    x ∈ dsResidual N (seedSet s) n ↔ x ∈ dsResidual N (seedSet t) n := by
  induction n generalizing x with
  | zero =>
    change s x = true ↔ t x = true
    rw [h (by simp [dsSupport])]
  | succ n ih =>
    have hx : EqOn s t (dsSupport N n x : Set (Lattice d)) := fun _ hy =>
      h (Finset.mem_union_left _ hy)
    have hy (y : Lattice d) (hy : y ∈ N n x) :
        EqOn s t (dsSupport N n y : Set (Lattice d)) := fun _ hz =>
      h (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,hy,hz⟩))
    change (_ ∧ ∃ y ∈ N n x, y ∈ dsResidual N (seedSet s) n) ↔
      (_ ∧ ∃ y ∈ N n x, y ∈ dsResidual N (seedSet t) n)
    simp only [ih x hx]
    refine and_congr_right fun _ => ?_
    exact ⟨fun ⟨y,h₁,h₂⟩ => ⟨y,h₁,(ih y (hy y h₁)).mp h₂⟩,
      fun ⟨y,h₁,h₂⟩ => ⟨y,h₁,(ih y (hy y h₁)).mpr h₂⟩⟩

def dsResidualEvent {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d) : Set (SeedField d) :=
  {s | x ∈ dsResidual N (seedSet s) n}

theorem ds_residual_factors_through {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d) :
    ∃ A : Set ((dsSupport N n x) → Bool), MeasurableSet A ∧
      dsResidualEvent N n x = (fun s : SeedField d => fun i : dsSupport N n x => s i) ⁻¹' A := by
  let J := dsSupport N n x
  let f (s : SeedField d) : J → Bool := fun i => s i
  refine ⟨f '' dsResidualEvent N n x,MeasurableSet.of_discrete,?_⟩
  ext s
  constructor
  · exact fun h => ⟨s,h,rfl⟩
  · rintro ⟨t,ht,he⟩
    exact (ds_residual_supported N n x t s (fun i hi => congrFun he ⟨i,hi⟩)).mp ht

theorem ds_iid_residual_pair {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x y : Lattice d) (hd : Disjoint (dsSupport N n x) (dsSupport N n y))
    (ν : Measure (SeedField d)) (p : ℝ) (hν : BernoulliSites d p ν) :
    ν (dsResidualEvent N n x ∩ dsResidualEvent N n y) =
      ν (dsResidualEvent N n x) * ν (dsResidualEvent N n y) := by
  obtain ⟨A,hA,heA⟩ := ds_residual_factors_through N n x
  obtain ⟨B,hB,heB⟩ := ds_residual_factors_through N n y
  have hi := hν.2.2.2.1.indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  rw [heA,heB]
  exact hi.measure_inter_preimage_eq_mul A B hA hB

theorem ds_iid_residual_step {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d)
    (hd : ∀ y ∈ N n x, Disjoint (dsSupport N n x) (dsSupport N n y))
    (ν : Measure (SeedField d)) (p : ℝ) (hν : BernoulliSites d p ν)
    (b : ℝ≥0∞) (hb : ∀ x, ν (dsResidualEvent N n x) ≤ b) :
    ν (dsResidualEvent N (n+1) x) ≤ (N n x).card * b^2 := by
  have he : dsResidualEvent N (n+1) x =
      ⋃ y ∈ N n x, dsResidualEvent N n x ∩ dsResidualEvent N n y := by
    ext s
    simp only [dsResidualEvent,mem_setOf_eq,dsResidual,mem_iUnion,mem_inter_iff]
    tauto
  rw [he]
  calc
    _ ≤ ∑ y ∈ N n x, ν (dsResidualEvent N n x ∩ dsResidualEvent N n y) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ N n x, b^2 := Finset.sum_le_sum fun y hy => by
      rw [ds_iid_residual_pair N n x y (hd y hy) ν p hν,pow_two]
      exact mul_le_mul' (hb x) (hb y)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms ds_iid_residual_pair
#print axioms ds_iid_residual_step
end SIR
