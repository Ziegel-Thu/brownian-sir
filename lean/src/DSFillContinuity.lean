import DSLatticeAnnuli

noncomputable section
open Classical Set
namespace SIR

def dsOuterBoundary {d : ℕ} (A : Set (Lattice d)) : Set (Lattice d) :=
  {y | y ∉ A ∧ ∃ x ∈ A, ExternalAdjacent x y}

theorem ds_adjacent_l1 {d : ℕ} {x y : Lattice d} (h : ExternalAdjacent x y) :
    dsL1 x y = 1 := by
  obtain ⟨i,hi,hother⟩ := h
  have hone : (x i-y i).natAbs = 1 := by rcases hi with hi | hi <;> omega
  unfold dsL1
  rw [Finset.sum_eq_single i]
  · exact hone
  · intro j _ hj
    rw [hother j hj,sub_self]
    rfl
  · simp

theorem ds_outerBoundary_finite {d : ℕ} {A : Set (Lattice d)} (h : A.Finite) :
    (dsOuterBoundary A).Finite := by
  apply (h.biUnion fun x _ => (dsLatticeBox 1 x).finite_toSet).subset
  rintro y ⟨_,x,hx,hxy⟩
  exact mem_biUnion hx (ds_l1_mem_box _ _ _ ((ds_adjacent_l1 hxy).le))

theorem ds_connected_component_boundary {d : ℕ} (C : Set (Lattice d)) (x : Lattice d) :
    dsOuterBoundary {y | ExternalConnectedIn Cᶜ x y} ⊆ C := by
  rintro y ⟨hnot,z,hz,hadj⟩
  by_contra hy
  exact hnot (ExternalConnectedIn.step hz hadj hy)

theorem ds_conn_stays_inside {d : ℕ} {C A : Set (Lattice d)} {x y : Lattice d}
    (hx : x ∈ A) (hbd : dsOuterBoundary A ⊆ C)
    (h : ExternalConnectedIn Cᶜ x y) : y ∈ A := by
  induction h with
  | refl _ => exact hx
  | step _ hadj hz ih =>
    by_contra hh
    exact hz (hbd ⟨hh,_,ih,hadj⟩)

/-- Filled-in finite complement components are already sealed at a finite
scale. The proof uses the finite actual lattice boundary, not a compactness
argument that could lose a connection at infinity. -/
theorem ds_fill_iUnion_nat {d : ℕ} (C : ℕ → Set (Lattice d)) (hC : Monotone C) :
    dsFill (⋃ n, C n) = ⋃ n, dsFill (C n) := by
  apply Subset.antisymm ?_ ?_
  · intro x hx
    rcases hx with h | h
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    by_cases hmem : x ∈ ⋃ n, C n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    let A := {y | ExternalConnectedIn (⋃ n, C n)ᶜ x y}
    have hA : A.Finite := h
    have hxA : x ∈ A := .refl x hmem
    let B := dsOuterBoundary A
    have hB : B.Finite := ds_outerBoundary_finite hA
    have hsub : B ⊆ ⋃ n, C n := ds_connected_component_boundary _ _
    have he (a : B) : ∃ n, a.val ∈ C n := mem_iUnion.mp (hsub a.property)
    let f (a : B) : ℕ := (he a).choose
    letI : Fintype B := hB.fintype
    let k := Finset.univ.sup f
    have hBk : B ⊆ C k := by
      intro y hy
      exact hC (Finset.le_sup (Finset.mem_univ (⟨y,hy⟩ : B))) (he ⟨y,hy⟩).choose_spec
    refine mem_iUnion.mpr ⟨k,Or.inr (hA.subset ?_)⟩
    intro y hy
    exact ds_conn_stays_inside hxA hBk hy
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ds_fill_mono (subset_iUnion C n) hn

#print axioms ds_fill_iUnion_nat
end SIR
