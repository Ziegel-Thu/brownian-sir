import DSFillContinuity

noncomputable section
open Classical Set
namespace SIR

theorem ds_conn_first_exit {d : ℕ} {A B : Set (Lattice d)} {x y : Lattice d}
    (hx : x ∈ B) (hA : ExternalConnectedIn A x y) (hB : ¬ ExternalConnectedIn B x y) :
    ∃ z w, ExternalConnectedIn B x z ∧ ExternalAdjacent z w ∧ w ∈ A ∧ w ∉ B := by
  induction hA with
  | refl _ => exact (hB (.refl _ hx)).elim
  | @step z w hza hzw hwA ih =>
    by_cases hzB : ExternalConnectedIn B x z
    · have hwB : w ∉ B := fun hm => hB (.step hzB hzw hm)
      exact ⟨_,_,hzB,hzw,hwA,hwB⟩
    · exact ih hzB

/-- Every newly filled site can reach a newly added raw site without leaving
the new filled region. The key step finds the first exit from a finite
complement component along a path in the old complement. -/
theorem ds_fill_new_witness {d : ℕ} {C D : Set (Lattice d)} (hCD : C ⊆ D)
    (x : Lattice d) (hx : x ∈ dsFill D) (hx' : x ∉ dsFill C) :
    ∃ y ∈ D \ C, ExternalConnectedIn (dsFill D) x y := by
  change x ∈ D ∪ {z | {y | ExternalConnectedIn Dᶜ z y}.Finite} at hx
  have hxC : x ∉ C := fun h => hx' (Or.inl h)
  have hnonfin : ¬ {y | ExternalConnectedIn Cᶜ x y}.Finite := fun h => hx' (Or.inr h)
  rcases hx with hxD | hf
  · exact ⟨x,⟨hxD,hxC⟩,.refl x (Or.inl hxD)⟩
  by_cases hxD : x ∈ D
  · exact ⟨x,⟨hxD,hxC⟩,.refl x (Or.inl hxD)⟩
  have hnotin : ¬ {y | ExternalConnectedIn Cᶜ x y} ⊆ {y | ExternalConnectedIn Dᶜ x y} :=
    fun h => hnonfin (hf.subset h)
  obtain ⟨y,hy,hy'⟩ : ∃ y, ExternalConnectedIn Cᶜ x y ∧ ¬ ExternalConnectedIn Dᶜ x y := by
    by_contra! hn
    exact hnotin (fun y hy => hn y hy)
  obtain ⟨z,w,hz,hzw,hwC,hwD⟩ := ds_conn_first_exit hxD hy hy'
  have hw : w ∈ D := not_not.mp hwD
  have hfillPath : ∀ y, ExternalConnectedIn Dᶜ x y → ExternalConnectedIn (dsFill D) x y := by
    intro y hy
    induction hy with
    | refl _ => exact .refl x (Or.inr hf)
    | @step v w hxy hadj hwc ih =>
      -- The complement component of each reachable site is the same finite component.
      have htrans : ∀ u, ExternalConnectedIn Dᶜ w u → ExternalConnectedIn Dᶜ x u := by
        intro u hu
        have hxw := ExternalConnectedIn.step hxy hadj hwc
        induction hu with
        | refl _ => exact hxw
        | step _ h₁ h₂ ih => exact .step ih h₁ h₂
      exact .step ih hadj (Or.inr (hf.subset (fun u hu => htrans u hu)))
  exact ⟨w,⟨hw,hwC⟩,.step (hfillPath _ hz) hzw (Or.inl hw)⟩

#print axioms ds_fill_new_witness
end SIR
