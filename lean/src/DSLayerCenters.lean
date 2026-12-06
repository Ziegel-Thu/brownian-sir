import DSSuccessorLeafSplit

noncomputable section
open Classical Set
namespace SIR

def dsClusterCells {d : ℕ} (L : Set (Lattice d)) (A : ℕ) :=
  {C : Set (Lattice d) // ∃ x ∈ L, C = L ∩ dsBall A x}

def dsClusterCenter {d : ℕ} {L : Set (Lattice d)} {A : ℕ}
    (i : dsClusterCells L A) : Lattice d := i.property.choose

theorem ds_clusterCell_eq {d : ℕ} {L : Set (Lattice d)} {A u : ℕ}
    (hgap : ∀ x ∈ L, ∀ y ∈ L, dsL1 x y ≤ A ∨ u < dsL1 x y)
    (hA : 2*A ≤ u) {x y : Lattice d} (hx : x ∈ L) (hy : y ∈ L) (hxy : dsL1 x y ≤ A) :
    L ∩ dsBall A x = L ∩ dsBall A y := by
  have hsym : dsL1 y x ≤ A := by rwa [ds_l1_comm]
  ext z
  constructor
  · rintro ⟨hz,hxz⟩
    exact ⟨hz,ds_island_near_trans L A u hgap hA hy hz hsym hxz⟩
  · rintro ⟨hz,hyz⟩
    exact ⟨hz,ds_island_near_trans L A u hgap hA hx hz hxy hyz⟩

theorem ds_cluster_center_mem {d : ℕ} {L : Set (Lattice d)} {A : ℕ} (i : dsClusterCells L A) :
    dsClusterCenter i ∈ L := i.property.choose_spec.1

theorem ds_cluster_center_cell {d : ℕ} {L : Set (Lattice d)} {A : ℕ} (i : dsClusterCells L A) :
    i.val = L ∩ dsBall A (dsClusterCenter i) := i.property.choose_spec.2

theorem ds_cluster_centers_separated {d : ℕ} {L : Set (Lattice d)} {A u : ℕ}
    (hgap : ∀ x ∈ L, ∀ y ∈ L, dsL1 x y ≤ A ∨ u < dsL1 x y)
    (hA : 2*A ≤ u) {i j : dsClusterCells L A} (hne : i ≠ j) :
    u < dsL1 (dsClusterCenter i) (dsClusterCenter j) := by
  rcases hgap _ (ds_cluster_center_mem i) _ (ds_cluster_center_mem j) with hn | hn
  · apply False.elim
    apply hne
    apply Subtype.ext
    rw [ds_cluster_center_cell i,ds_cluster_center_cell j]
    exact ds_clusterCell_eq hgap hA (ds_cluster_center_mem i) (ds_cluster_center_mem j) hn
  · exact hn

theorem ds_cluster_centers_cover {d : ℕ} {L : Set (Lattice d)} {A : ℕ} {x : Lattice d}
    (hx : x ∈ L) : ∃ i : dsClusterCells L A, dsL1 (dsClusterCenter i) x ≤ A := by
  let i : dsClusterCells L A := ⟨L ∩ dsBall A x,x,hx,rfl⟩
  refine ⟨i,?_⟩
  have hh : x ∈ i.val := ⟨hx,by simp [dsBall,ds_l1_self]⟩
  rw [ds_cluster_center_cell i] at hh
  exact hh.2

theorem ds_annular_center_geometry {d : ℕ} (Q : ℕ) (hQ : 24 ≤ Q) (s : SeedField d) (n : ℕ) :
    let u := dsQuadraticScales Q
    let L := dsLayer (dsLatticeAnnuli u) (seedSet s) n
    let A := 2*dsRadiusBudget u n
    (∀ i j : dsClusterCells L A, i ≠ j → u n < dsL1 (dsClusterCenter i) (dsClusterCenter j)) ∧
    (∀ x ∈ L, ∃ i : dsClusterCells L A, dsL1 (dsClusterCenter i) x ≤ 4*dsPreviousScale Q n) := by
  dsimp only
  have hb := ds_quadscales_budget Q (by omega) n
  have hr : 24*dsPreviousScale Q n ≤ dsQuadraticScales Q n :=
    (Nat.mul_le_mul_right _ hQ).trans (ds_quadscales_ratio Q (by omega) n)
  refine ⟨?_,?_⟩
  · intro i j hn
    exact ds_cluster_centers_separated
      (fun x hx y hy => ds_layer_gap _ _ _ hx hy) (by omega) hn
  · intro x hx
    obtain ⟨i,hi⟩ := ds_cluster_centers_cover (A := 2*dsRadiusBudget (dsQuadraticScales Q) n) hx
    exact ⟨i,by omega⟩

#print axioms ds_annular_center_geometry
end SIR
