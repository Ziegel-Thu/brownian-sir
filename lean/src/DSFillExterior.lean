import DSFillStarCover

noncomputable section
open Classical Set
namespace SIR

theorem ds_exterior_component_eq {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (h : ExternalConnectedIn Cᶜ x y) :
    {z | ExternalConnectedIn Cᶜ x z} = {z | ExternalConnectedIn Cᶜ y z} := by
  ext z
  exact ⟨ds_conn_trans (ds_conn_reverse h),ds_conn_trans h⟩

theorem ds_exterior_path {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (hx : x ∉ dsFill C) (h : ExternalConnectedIn Cᶜ x y) :
    ExternalConnectedIn (dsFill C)ᶜ x y := by
  have hyp (w) (h : ExternalConnectedIn Cᶜ x w) : w ∉ dsFill C := by
    rintro (hw | hw)
    · have hn : w ∉ C := by cases h <;> assumption
      exact hn hw
    · apply hx
      right
      change {z | ExternalConnectedIn Cᶜ x z}.Finite
      rw [ds_exterior_component_eq h]
      exact hw
  induction h with
  | refl _ => exact .refl _ hx
  | step h he hw ih => exact .step ih he (hyp _ (.step h he hw))

theorem ds_fill_idem {d : ℕ} (C : Set (Lattice d)) :
    dsFill (dsFill C) = dsFill C := by
  refine Subset.antisymm ?_ (fun _ h => Or.inl h)
  rintro x (hx | hx)
  · exact hx
  by_contra hn
  exact hn (Or.inr (hx.subset (fun _ h => ds_exterior_path hn h)))

theorem ds_fill_inner_boundary {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (hx : x ∈ dsFill C) (hy : y ∉ dsFill C) (he : ExternalAdjacent x y) :
    x ∈ C := by
  by_contra hn
  have hp : ExternalConnectedIn Cᶜ y x :=
    .step (.refl y (fun h => hy (Or.inl h))) (ds_adjacent_symm he) hn
  have h := ds_exterior_path hy hp
  have hf : x ∉ dsFill C := by cases h <;> assumption
  exact hf hx

#print axioms ds_exterior_path
#print axioms ds_fill_idem
#print axioms ds_fill_inner_boundary
end SIR
