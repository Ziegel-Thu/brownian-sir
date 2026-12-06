import DSCaptureOutsideGate

noncomputable section
open Classical Set
namespace SIR

theorem ds_small_macro_gate_cost {d : ℕ} {I : Type*} (a : Lattice d) (R M l : ℕ)
    (O G : Set (Lattice d)) (D : I → Set (Lattice d))
    (hD : ∀ i, D i ⊆ O)
    (hG : ∀ v w, ExternalConnectedIn G v w → dsL1 v w ≤ M)
    (hmetric : DSStageMetric O G 2)
    {x y : Lattice d} (hx : x ∈ dsMacroObstacle a R G)
    (hy : y ∉ dsMacroObstacle a R G)
    (hfar : d*(R+M+2)+(M+1)+2*l ≤ dsL1 a y)
    {n : ℕ} (p : DSCostWalk (⋃ i,D i) x n y) : l ≤ n := by
  have hsub : (⋃ i,D i) ⊆ O := iUnion_subset hD
  have hw : ∀ x ∈ (univ : Set (Lattice d)), ∀ y ∈ (univ : Set (Lattice d)),
      ExternalAdjacent x y → dsOuterEdgeCost O x y ≤ dsOuterEdgeCost (⋃ i,D i) x y := by
    intro x _ y _ _
    by_cases h : x ∈ ⋃ i,D i ∨ y ∈ ⋃ i,D i
    · have h' : x ∈ O ∨ y ∈ O := h.elim (fun h => Or.inl (hsub h)) (fun h => Or.inr (hsub h))
      simp [dsOuterEdgeCost,h,h']
    · simp only [dsOuterEdgeCost,if_neg h]
      split <;> omega
  obtain ⟨m,hm,hp⟩ := ds_graphRoute_mono_weight (W := univ) Subset.rfl hw (ds_graphRoute_of_costWalk p)
  exact (ds_blue_macro_crossing_lower a R M l O G hG hmetric hx hy hfar
    (ds_costWalk_of_graphRoute hp)).trans hm

theorem ds_macro_gate_entry_before_seed {d : ℕ} {κ : ℝ}
    {S M B : Set (Lattice d)} {h : ExternalSSPInput d} {T : ℝ}
    (ha : DSRestrictedSSP κ S M h T) (hin : Disjoint (dsInnerBoundary M) B)
    {x : Lattice d} {t : ℝ} (hxM : x ∈ M) (hxB : x ∈ B) (hxt : h.time x = some t) (ht : t ≤ T) :
    ∃ y ∈ dsOuterBoundary B, ∃ u ≤ t, h.time y = some u := by
  obtain ⟨v,hv,hp⟩ := ds_restricted_inlet_path ha hxM ht hxt
  have hvB : v ∉ B := disjoint_left.mp hin hv
  have hstart (V : Set (Lattice d)) (u w) (p : ExternalConnectedIn V u w) : u ∈ V := by
    induction p with
    | refl h => exact h
    | step _ _ _ ih => exact ih
  let V := (M ∩ dsOccupiedAt h t) ∩ Bᶜ
  have hNo : ¬ ExternalConnectedIn V v x := by
    intro hh
    have hw : x ∈ V := by cases hh <;> assumption
    exact hw.2 hxB
  obtain ⟨y,z,hy,he,hz,hz'⟩ := ds_conn_first_exit (B := V) ⟨hstart _ v x hp,hvB⟩ hp hNo
  have hyV : y ∈ V := by cases hy <;> assumption
  exact ⟨y,⟨hyV.2,z,Classical.not_not.mp (fun h => hz' ⟨hz,h⟩),ds_adjacent_symm he⟩,hyV.1.2⟩

#print axioms ds_small_macro_gate_cost
#print axioms ds_macro_gate_entry_before_seed
end SIR
