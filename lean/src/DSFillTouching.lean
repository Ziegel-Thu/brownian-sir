import DSFillExterior

noncomputable section
open Classical Set
namespace SIR

theorem ds_fill_hulls_touching {d : ℕ} (hd : 2 ≤ d)
    {K J : Set (Lattice d)}
    (hsep : ∀ a ∈ K, ∀ b ∈ J, ¬ ExternalAdjacent a b)
    (hK : ∀ a ∈ K, a ∈ dsFill J → K ⊆ dsFill J)
    (hJ : ∀ b ∈ J, b ∈ dsFill K → J ⊆ dsFill K)
    {x y : Lattice d} (hx : x ∈ dsFill K) (hy : y ∈ dsFill J)
    (hxy : x = y ∨ ExternalAdjacent x y) :
    dsFill K ⊆ dsFill J ∨ dsFill J ⊆ dsFill K := by
  have hmeet (z) (hzK : z ∈ dsFill K) (hzJ : z ∈ dsFill J) :
      K ⊆ dsFill J ∨ J ⊆ dsFill K := by
    obtain ⟨a,⟨ha,_⟩,hp⟩ :=
      ds_fill_new_witness (empty_subset K) z hzK (by simp [ds_fill_empty hd])
    by_cases haJ : a ∈ dsFill J
    · exact Or.inl (hK a ha haJ)
    · have hNo : ¬ ExternalConnectedIn (dsFill J) z a := by
        intro hh
        have hmem : a ∈ dsFill J := by cases hh <;> assumption
        exact haJ hmem
      have hNo' : ¬ ExternalConnectedIn (dsFill J ∩ dsFill K) z a := by
        intro hh
        exact hNo (ds_conn_mono inter_subset_left hh)
      obtain ⟨v',w',hv',he',hw'K,hw'⟩ := ds_conn_first_exit (B := dsFill J ∩ dsFill K) ⟨hzJ,hzK⟩ hp hNo'
      have hv'' : v' ∈ dsFill J ∩ dsFill K := by cases hv' <;> assumption
      have hw'J : w' ∉ dsFill J := fun hh => hw' ⟨hh,hw'K⟩
      exact Or.inr (hJ v' (ds_fill_inner_boundary hv''.1 hw'J he') hv''.2)
  have hsub : K ⊆ dsFill J ∨ J ⊆ dsFill K := by
    rcases hxy with rfl | hxy
    · exact hmeet x hx hy
    · by_cases hxJ : x ∈ dsFill J
      · exact hmeet x hx hxJ
      by_cases hyK : y ∈ dsFill K
      · exact hmeet y hyK hy
      exact (hsep x (ds_fill_inner_boundary hx hyK hxy) y
        (ds_fill_inner_boundary hy hxJ (ds_adjacent_symm hxy)) hxy).elim
  rcases hsub with h | h
  · exact Or.inl (ds_fill_idem J ▸ ds_fill_mono h)
  · exact Or.inr (ds_fill_idem K ▸ ds_fill_mono h)

#print axioms ds_fill_hulls_touching
end SIR
