import DSFilledStarDiameter

noncomputable section
open Classical Set
namespace SIR

def dsClusterCloud {d : ℕ} {L : Set (Lattice d)} {A : ℕ}
    (i : dsClusterCells L A) (r : ℕ) : Set (Lattice d) := dsCloud i.val r

theorem ds_cluster_cloud_union {d : ℕ} (L : Set (Lattice d)) (A r : ℕ) :
    ⋃ i : dsClusterCells L A, dsClusterCloud i r = dsCloud L r := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp hi
    rw [ds_cluster_center_cell i] at hz
    exact mem_iUnion₂.mpr ⟨z,hz.1,he⟩
  · intro hx
    obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp hx
    let i : dsClusterCells L A := ⟨L ∩ dsBall A z,z,hz,rfl⟩
    have hzi : z ∈ i.val := ⟨hz,by simp [dsBall,ds_l1_self]⟩
    exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨z,hzi,he⟩⟩

theorem ds_cluster_cloud_ball {d : ℕ} {L : Set (Lattice d)} {A : ℕ}
    (i : dsClusterCells L A) (r : ℕ) :
    dsClusterCloud i r ⊆ dsBall (A+r) (dsClusterCenter i) := by
  intro x hx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp hx
  rw [ds_cluster_center_cell i] at hz
  exact (ds_l1_triangle _ _ _).trans (Nat.add_le_add hz.2 hzx)

theorem ds_cluster_clouds_far {d : ℕ} {L : Set (Lattice d)} {A u r M : ℕ}
    (hgap : ∀ x ∈ L, ∀ y ∈ L, dsL1 x y ≤ A ∨ u < dsL1 x y)
    (hA : 2*A ≤ u) (hsep : M + 2*d + 2*(A+r) ≤ u)
    {i j : dsClusterCells L A} (hne : i ≠ j)
    {x y : Lattice d} (hx : x ∈ dsClusterCloud i r) (hy : y ∈ dsClusterCloud j r) :
    M + 2*d < dsL1 x y := by
  have hx' := ds_cluster_cloud_ball i r hx
  have hy' := ds_cluster_cloud_ball j r hy
  have hs := ds_cluster_centers_separated hgap hA hne
  have h1 := ds_l1_triangle (dsClusterCenter i) x (dsClusterCenter j)
  have h2 := ds_l1_triangle x y (dsClusterCenter j)
  rw [ds_l1_comm y (dsClusterCenter j)] at h2
  change dsL1 (dsClusterCenter i) x ≤ A+r at hx'
  change dsL1 (dsClusterCenter j) y ≤ A+r at hy'
  omega

/-- Actual geometry at an arbitrary carved layer. All new points of the
filled prefix lie in explicit boxes around its separated seed clusters. -/
theorem ds_annular_new_fill_containers {d : ℕ} (hd : 2 ≤ d)
    (Q : ℕ) (hQ : 24 ≤ Q) (b : ℕ → ℕ) (s : SeedField d) (n M : ℕ)
    (hold : ∀ x y, DSPathIn DSStarAdjacent (dsMetricPrefix Q b s n) x y → dsL1 x y ≤ M)
    (hsep : M+2*d+2*(2*dsRadiusBudget (dsQuadraticScales Q) n+b n) ≤ dsQuadraticScales Q n) :
    let L := dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) n
    let A := 2*dsRadiusBudget (dsQuadraticScales Q) n
    dsMetricPrefix Q b s (n+1) ⊆ dsMetricPrefix Q b s n ∪
      ⋃ i : dsClusterCells L A, dsBoxRegion (dsClusterCenter i) (A+b n+M+d) := by
  let u := dsQuadraticScales Q
  let L := dsLayer (dsLatticeAnnuli u) (seedSet s) n
  let A := 2*dsRadiusBudget u n
  dsimp only
  rw [ds_metricPrefix_succ_raw_cloud, ← ds_cluster_cloud_union L A (b n)]
  apply ds_fill_layer_containers hd _ (fun i => dsClusterCloud i (b n)) dsClusterCenter (A+b n) M
    (ds_fill_idem _) hold (fun i => ds_cluster_cloud_ball i (b n))
  intro i j hij x hx y hy
  have hA : 2*A ≤ u n := by
    have hh := ds_quadscales_budget Q (by omega) n
    have hr := ds_quadscales_ratio Q (by omega) n
    have hm := (Nat.mul_le_mul_right (dsPreviousScale Q n) hQ).trans hr
    dsimp [u,A]
    omega
  exact ds_cluster_clouds_far (fun x hx y hy => ds_layer_gap u _ n hx hy)
    hA hsep hij hx hy

#print axioms ds_annular_new_fill_containers
end SIR
