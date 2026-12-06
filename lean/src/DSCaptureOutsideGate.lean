import DSBlueGuardTravel

noncomputable section
open Classical Set
namespace SIR

/-- A red gate fences the fresh region. Outside it, unchanged old patches
can be reused without any comparison to a different SSP trajectory. -/
theorem ds_capture_outside_closed_gate {d : ℕ} {I : Type*} {κ : ℝ}
    {S M B H : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hGate : ∀ x ∈ B, ∀ y ∈ M, ExternalAdjacent x y → y ∉ B → y ∈ H)
    (hCD : ∀ i, C i ⊆ D i) (hD : ∀ i, D i ⊆ M \ (B ∪ H))
    (hS : S ∩ (M \ (B ∪ H)) ⊆ ⋃ i, C i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hlocal : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hSafe : Disjoint H (dsBlueAt h T)) :
    dsBlueAt h T ∩ M ⊆ B ∪ ⋃ i, C i := by
  let V := M \ (B∪H)
  have hv : V ⊆ M := diff_subset
  have hR := ds_restrict_restricted_without_blue_inlet ha hv (by
    intro x hx y hy he hxb
    have hx' : x ∈ B ∪ H := Classical.not_not.mp (fun h => hx.2 ⟨hx.1,h⟩)
    rcases hx' with hB | hH
    · exact hy.2 (Or.inr (hGate x hB y hy.1 he (fun hh => hy.2 (Or.inl hh))))
    · exact disjoint_left.mp hSafe hH hxb)
  have hC : dsBlueAt h T ∩ V ⊆ ⋃ i, C i :=
    ds_nested_local_patch C D hCD hD
      (fun _ h => hS ⟨h.1.1,h.2⟩) hnb hsep
      (fun i h t hR => ds_restricted_seed_congr hR (by
        intro y hy u hu he
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hD i hy⟩,h.2⟩⟩)
          |> hlocal i h t) hR
  rintro y ⟨hy,hyM⟩
  by_cases hyB : y ∈ B
  · exact Or.inl hyB
  have hyH : y ∉ H := fun h => disjoint_left.mp hSafe h hy
  exact Or.inr (hC ⟨hy,hyM,fun hh => hh.elim hyB hyH⟩)

#print axioms ds_capture_outside_closed_gate
end SIR
