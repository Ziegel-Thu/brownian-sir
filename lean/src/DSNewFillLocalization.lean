import DSLayerCenters

noncomputable section
open Classical Set
namespace SIR

theorem ds_fill_union_left_idem {d : ℕ} (A B : Set (Lattice d)) :
    dsFill (dsFill A ∪ B) = dsFill (A ∪ B) := by
  refine Subset.antisymm ?_ (ds_fill_mono (union_subset_union (fun _ h => Or.inl h) Subset.rfl))
  have h : dsFill A ∪ B ⊆ dsFill (A ∪ B) := by
    rintro x (hx | hx)
    · exact ds_fill_mono subset_union_left hx
    · exact Or.inl (Or.inr hx)
  exact (ds_fill_mono h).trans (by rw [ds_fill_idem])

theorem ds_metricPrefix_succ_raw_cloud {d : ℕ} (Q : ℕ) (b : ℕ → ℕ) (s : SeedField d) (k : ℕ) :
    dsMetricPrefix Q b s (k+1) =
      dsFill (dsMetricPrefix Q b s k ∪
        dsCloud (dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) k) (b k)) := by
  unfold dsMetricPrefix
  rw [ds_fill_union_left_idem,ds_rawPrefix_succ]

/-- Newly filled points (not just new raw balls) are localized around
one fresh cluster center with a radius controlled by the actual component's
diameter. Useful with small c-plus diameter and large guard radius. -/
theorem ds_new_fill_near_layer_center {d : ℕ} (Q : ℕ) (hQ : 24 ≤ Q)
    (b : ℕ → ℕ) (s : SeedField d) (k D : ℕ)
    (hdiam : ∀ x y, ExternalConnectedIn (dsMetricPrefix Q b s (k+1)) x y → dsL1 x y ≤ D)
    {x : Lattice d} (hx : x ∈ dsMetricPrefix Q b s (k+1) \ dsMetricPrefix Q b s k) :
    ∃ i : dsClusterCells
        (dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) k)
        (2*dsRadiusBudget (dsQuadraticScales Q) k),
      dsL1 (dsClusterCenter i) x ≤ 4*dsPreviousScale Q k + b k + D := by
  let L := dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) k
  have hsub : dsMetricPrefix Q b s k ⊆ dsMetricPrefix Q b s k ∪ dsCloud L (b k) := subset_union_left
  obtain ⟨y,hy,hp⟩ := ds_fill_new_witness hsub x
    (by rw [← ds_metricPrefix_succ_raw_cloud]; exact hx.1)
    (by simpa only [dsMetricPrefix,ds_fill_idem] using hx.2)
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hy.1.resolve_left hy.2)
  obtain ⟨i,hi⟩ := (ds_annular_center_geometry Q hQ s k).2 z hz
  have hxy : dsL1 x y ≤ D := hdiam _ _ (by rwa [ds_metricPrefix_succ_raw_cloud])
  have hh := ds_l1_triangle (dsClusterCenter i) z x
  have hh' := ds_l1_triangle z y x
  rw [ds_l1_comm y x] at hh'
  change dsL1 z y ≤ b k at hzy
  exact ⟨i,by omega⟩

#print axioms ds_metricPrefix_succ_raw_cloud
#print axioms ds_new_fill_near_layer_center
end SIR
