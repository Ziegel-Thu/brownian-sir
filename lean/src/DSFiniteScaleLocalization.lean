import DSFillNewWitness
import DSLocalizedProbability

noncomputable section
open Classical Set
namespace SIR

def dsEngulfBefore {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d)) (n : ℕ) : Set (Lattice d) :=
  {y | ∃ k < n, ∃ x, x ∈ dsLayer N S k ∧ y ∈ A k x}

theorem ds_engulfBefore_mono {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d)) :
    Monotone (dsEngulfBefore N A S) := by
  rintro m n h _ ⟨k,hk,x,hx,hy⟩
  exact ⟨k,hk.trans_le h,x,hx,hy⟩

theorem ds_engulf_iUnion {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d)) :
    dsEngulf N A S = ⋃ n, dsEngulfBefore N A S n := by
  ext y
  constructor
  · rintro ⟨k,x,hx,hy⟩
    exact mem_iUnion.mpr ⟨k+1,k,Nat.lt_succ_self k,x,hx,hy⟩
  · intro hy
    obtain ⟨n,k,_,x,hx,he⟩ := mem_iUnion.mp hy
    exact ⟨k,x,hx,he⟩

theorem ds_engulfBefore_step_new {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d)) (n : ℕ) (y : Lattice d)
    (hy : y ∈ dsEngulfBefore N A S (n+1) \ dsEngulfBefore N A S n) :
    ∃ x, x ∈ dsLayer N S n ∧ y ∈ A n x := by
  obtain ⟨⟨k,hk,x,hx,he⟩,hn⟩ := hy
  have hkn : k = n := by
    by_contra hh
    exact hn ⟨k,by omega,x,hx,he⟩
  exact ⟨x,hkn ▸ hx,hkn ▸ he⟩

/-- Localizing the infinite filled union from its finite-scale diameter
bound. Outside the initial filled core, any new point has a witness
seed at the first scale where it belongs to the filled region. -/
theorem ds_fill_localized_of_finite_diameter {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d))
    (r u : ℕ → ℕ)
    (hball : ∀ n z y, y ∈ A n z → dsL1 y z ≤ u n)
    (hdiam : ∀ n x y, ExternalConnectedIn (dsFill (dsEngulfBefore N A S (n+1))) x y →
      dsL1 x y ≤ r n)
    (x : Lattice d) (hx : x ∈ dsFill (dsEngulf N A S))
    (hx₀ : x ∉ dsFill (dsEngulfBefore N A S 0)) :
    ∃ n z, z ∈ dsLatticeBox (r n+u n) x ∧ z ∈ dsLayer N S n := by
  rw [ds_engulf_iUnion,ds_fill_iUnion_nat _ (ds_engulfBefore_mono N A S)] at hx
  let he := mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro hh
    have h := Nat.find_spec he
    rw [hh] at h
    exact hx₀ h)
  have hnext : x ∈ dsFill (dsEngulfBefore N A S (n+1)) := by
    have h := Nat.find_spec he
    rwa [hn] at h
  have hold : x ∉ dsFill (dsEngulfBefore N A S n) := Nat.find_min he (by omega)
  obtain ⟨y,hy,hxy⟩ := ds_fill_new_witness
    (ds_engulfBefore_mono N A S (Nat.le_succ n)) x hnext hold
  obtain ⟨z,hz,hzy⟩ := ds_engulfBefore_step_new N A S n y hy
  refine ⟨n,z,ds_l1_mem_box _ _ _ ?_,hz⟩
  exact (ds_l1_triangle x y z).trans (Nat.add_le_add (hdiam n x y hxy) (hball n z y hzy))

#print axioms ds_fill_localized_of_finite_diameter
end SIR
