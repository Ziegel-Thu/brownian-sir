import DSFillTouching

noncomputable section
open Classical Set
namespace SIR

/-- Every star step can be realized by NN steps whose vertices all remain
within one star step of the initial endpoint. -/
theorem ds_starAdjacent_connected_cube {d : ℕ} {x y : Lattice d}
    (h : DSStarAdjacent x y) :
    ExternalConnectedIn {z | DSStarAdjacent x z} x y := by
  let C : Set (Lattice d) := {z | DSStarAdjacent x z}
  let f (s : Finset (Fin d)) : Lattice d := fun i => if i ∈ s then y i else x i
  have hf (s : Finset (Fin d)) : f s ∈ C := by
    intro i
    change (x i - f s i).natAbs ≤ 1
    by_cases hi : i ∈ s
    · simpa [f,hi] using h i
    · simp [f,hi]
  have hfix (s : Finset (Fin d)) : ExternalConnectedIn C x (f s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : f ∅ = x := by ext j; simp [f]
      rw [he]
      exact .refl x (he ▸ hf ∅)
    | @insert i s hi ih =>
      by_cases he : x i = y i
      · have he' : f (insert i s) = f s := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [f,hi,he]
          · simp [f,hj]
        rwa [he']
      · have hadj : ExternalAdjacent (f s) (f (insert i s)) := by
          refine ⟨i,?_,?_⟩
          · have hh := h i
            change (x i - y i).natAbs ≤ 1 at hh
            have ho : y i = x i + 1 ∨ y i = x i - 1 := by omega
            simpa [f,hi] using ho
          · intro j hj
            simp [f,hj]
        exact .step ih hadj (hf _)
  have he : f Finset.univ = y := by ext j; simp [f]
  rw [← he]
  exact hfix _

theorem ds_star_path_reverse {d : ℕ} {C : Set (Lattice d)} {a b : Lattice d}
    (p : DSPathIn DSStarAdjacent C a b) : DSPathIn DSStarAdjacent C b a := by
  induction p with
  | refl ha => exact .refl ha
  | step p he hz ih => exact dsPathIn_trans (.step (.refl hz) (ds_star_symm he)
      (dsPathIn_end p)) ih

theorem ds_star_comp_eq_of_mem {d : ℕ} {C : Set (Lattice d)} {a b : Lattice d}
    (h : b ∈ dsStarComp C a) : dsStarComp C a = dsStarComp C b := by
  ext z
  exact ⟨dsPathIn_trans (ds_star_path_reverse h), dsPathIn_trans h⟩

theorem ds_star_comp_separated {d : ℕ} {C : Set (Lattice d)} {a b : Lattice d}
    (hne : dsStarComp C a ≠ dsStarComp C b)
    {x y : Lattice d} (hx : x ∈ dsStarComp C a) (hy : y ∈ dsStarComp C b) :
    ¬ DSStarAdjacent x y := by
  intro he
  have hy' : y ∈ dsStarComp C a := DSPathIn.step hx he (dsPathIn_end hy)
  exact hne ((ds_star_comp_eq_of_mem hy').trans (ds_star_comp_eq_of_mem hy).symm)

theorem ds_star_hull_absorption {d : ℕ} {C : Set (Lattice d)} {a b : Lattice d}
    (hne : dsStarComp C a ≠ dsStarComp C b) {x : Lattice d}
    (hx : x ∈ dsStarComp C a) (hx' : x ∈ dsFill (dsStarComp C b)) :
    dsStarComp C a ⊆ dsFill (dsStarComp C b) := by
  intro y hy
  have p : DSPathIn DSStarAdjacent C x y := dsPathIn_trans (ds_star_path_reverse hx) hy
  have hreach (y : Lattice d) (p : DSPathIn DSStarAdjacent C x y) :
      y ∈ dsStarComp C a ∧ y ∈ dsFill (dsStarComp C b) := by
    induction p with
    | refl _ => exact ⟨hx,hx'⟩
    | @step v w p he hz ih =>
      have hreach := ds_conn_mono
        (fun v hv hv' => ds_star_comp_separated hne ih.1 hv' hv)
        (ds_starAdjacent_connected_cube he)
      refine ⟨DSPathIn.step ih.1 he hz,?_⟩
      by_contra hn
      have ht := ds_exterior_path hn (ds_conn_reverse hreach)
      have hh : v ∉ dsFill (dsStarComp C b) := by cases ht <;> assumption
      exact hh ih.2
  exact (hreach y p).2

theorem ds_star_hull_touching {d : ℕ} (hd : 2 ≤ d) {C : Set (Lattice d)}
    {a b x y : Lattice d}
    (hx : x ∈ dsFill (dsStarComp C a)) (hy : y ∈ dsFill (dsStarComp C b))
    (he : x = y ∨ ExternalAdjacent x y) :
    dsFill (dsStarComp C a) ⊆ dsFill (dsStarComp C b) ∨
      dsFill (dsStarComp C b) ⊆ dsFill (dsStarComp C a) := by
  by_cases h : dsStarComp C a = dsStarComp C b
  · rw [h]
    exact Or.inl Subset.rfl
  exact ds_fill_hulls_touching hd
    (fun x hx y hy he => ds_star_comp_separated h hx hy (ds_nn_star he))
    (fun _ hx => ds_star_hull_absorption h hx)
    (fun _ hy => ds_star_hull_absorption (Ne.symm h) hy) hx hy he

#print axioms ds_starAdjacent_connected_cube
#print axioms ds_star_hull_absorption
#print axioms ds_star_hull_touching
end SIR
