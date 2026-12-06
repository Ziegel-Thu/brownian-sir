import DSNewFillLocalization

noncomputable section
open Classical Set
namespace SIR

/-- Growing one separated cloud layer cannot create holes far from
that layer. The quantitative bound comes from the actual chosen star
component's bounding box, not the coarse diameter of the whole guard. -/
theorem ds_fill_layer_containers {d : ℕ} {I : Type*} (hd : 2 ≤ d)
    (O : Set (Lattice d)) (P : I → Set (Lattice d)) (a : I → Lattice d) (R M : ℕ)
    (hfill : dsFill O = O)
    (hold : ∀ x y, DSPathIn DSStarAdjacent O x y → dsL1 x y ≤ M)
    (hball : ∀ i, P i ⊆ dsBall R (a i))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, M + 2*d < dsL1 x y) :
    dsFill (O ∪ ⋃ i, P i) ⊆ O ∪ ⋃ i, dsBoxRegion (a i) (R+M+d) := by
  let S := O ∪ ⋃ i, P i
  intro x hx
  obtain ⟨z,hz,hzx⟩ := ds_fill_star_cover hd S x hx
  let K := dsStarComp S z
  by_cases htouch : ∃ i y, y ∈ P i ∧ y ∈ K
  · obtain ⟨i,y,hyP,hyK⟩ := htouch
    have hsub : K ⊆ dsBoxRegion (a i) (R+M+d) := by
      intro v hv
      have hv' : DSPathIn DSStarAdjacent S y v :=
        dsPathIn_trans (ds_star_path_reverse hyK) hv
      rcases dsPathIn_attached_island DSStarAdjacent d M O P
        (fun _ _ => ds_star_l1) hold hsep i hyP hv' with h | ⟨q,hq,w,he,hp⟩
      · rw [ds_boxRegion_eq]
        exact ds_l1_mem_box _ _ _ ((hball i h).trans (by omega))
      · have h1 := hold w v hp
        have h2 := ds_star_l1 he
        have h3 := hball i hq
        have h4 := ds_l1_triangle (a i) q v
        have h5 := ds_l1_triangle q w v
        change dsL1 (a i) q ≤ R at h3
        rw [ds_boxRegion_eq]
        exact ds_l1_mem_box _ _ _ (by omega)
    have hfillBox : dsFill K ⊆ dsBoxRegion (a i) (R+M+d) := by
      rw [ds_boxRegion_eq] at hsub ⊢
      exact ds_fill_preserves_box _ _ hsub
    exact Or.inr (mem_iUnion.mpr ⟨i,hfillBox hzx⟩)
  · have hsub : K ⊆ O := by
      intro y hyK
      rcases dsPathIn_end (show DSPathIn DSStarAdjacent S z y from hyK) with hy | hy
      · exact hy
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
        exact (htouch ⟨i,y,hi,hyK⟩).elim
    exact Or.inl (hfill ▸ ds_fill_mono hsub hzx)

theorem ds_centers_cloud_contained {d : ℕ} (Q : ℕ) (hQ : 24 ≤ Q)
    (s : SeedField d) (k r : ℕ) :
    let L := dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) k
    dsCloud L r ⊆ ⋃ i : dsClusterCells L (2*dsRadiusBudget (dsQuadraticScales Q) k),
      dsBall (4*dsPreviousScale Q k+r) (dsClusterCenter i) := by
  dsimp only
  intro x hx
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp hx
  obtain ⟨i,hi⟩ := (ds_annular_center_geometry Q hQ s k).2 z hz
  exact mem_iUnion.mpr ⟨i,(ds_l1_triangle _ _ _).trans (Nat.add_le_add hi hzx)⟩

#print axioms ds_fill_layer_containers
#print axioms ds_centers_cloud_contained
end SIR
