import DSGridWalk
import DSLargeComponents

noncomputable section
open Classical Set
namespace SIR

theorem ds_adjacent_symm {d : ℕ} {x y : Lattice d} (h : ExternalAdjacent x y) :
    ExternalAdjacent y x := by
  obtain ⟨i,hi,hr⟩ := h
  refine ⟨i,?_,fun j hj => (hr j hj).symm⟩
  rcases hi with hi | hi <;> omega

theorem ds_conn_reverse {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (h : ExternalConnectedIn C x y) : ExternalConnectedIn C y x := by
  induction h with
  | refl hx => exact .refl _ hx
  | @step v w hxy hadj hz ih =>
    have hx : v ∈ C := by
      cases hxy with
      | refl hx => exact hx
      | step _ _ hx => exact hx
    exact ds_conn_trans (.step (.refl _ hz) (ds_adjacent_symm hadj) hx) ih

theorem ds_move_coord_within {d : ℕ} (C : Set (Lattice d)) (x : Lattice d) (i : Fin d)
    (safe : ∀ z : ℤ, Function.update x i z ∈ C) (z : ℤ) :
    ExternalConnectedIn C x (Function.update x i z) := by
  refine Int.inductionOn' (motive := fun z => ExternalConnectedIn C x (Function.update x i z)) z (x i) ?_ ?_ ?_
  · have he : Function.update x i (x i) = x := Function.update_eq_self i x
    simpa only [he] using (ExternalConnectedIn.refl x (he ▸ safe (x i)))
  · intro k _ ih
    have ha : ExternalAdjacent (Function.update x i k) (Function.update x i (k+1)) := by
      exact ⟨i,Or.inl (by simp),fun j hj => by simp [Function.update_of_ne hj]⟩
    exact .step ih ha (safe _)
  · intro k _ ih
    have ha : ExternalAdjacent (Function.update x i k) (Function.update x i (k-1)) := by
      exact ⟨i,Or.inr (by simp),fun j hj => by simp [Function.update_of_ne hj]⟩
    exact .step ih ha (safe _)

theorem ds_connect_fixed_coord {d : ℕ} (C : Set (Lattice d))
    (x y : Lattice d) (i : Fin d) (hy : x i = y i)
    (safe : ∀ z : Lattice d, z i = x i → z ∈ C) :
    ExternalConnectedIn C x y := by
  let f (A : Finset (Fin d)) : Lattice d := fun j => if j ∈ A then y j else x j
  have hf (A : Finset (Fin d)) (hi : i ∉ A) : ExternalConnectedIn C x (f A) := by
    induction A using Finset.induction_on with
    | empty => exact .refl x (safe x rfl)
    | @insert j A hj ih =>
      have hji : j ≠ i := fun he => hi (he ▸ Finset.mem_insert_self j A)
      have hiA : i ∉ A := fun hh => hi (Finset.mem_insert_of_mem hh)
      have he : Function.update (f A) j (y j) = f (insert j A) := by
        funext k
        by_cases hk : k = j
        · subst k; simp [f]
        · simp [f,hk,Function.update_of_ne]
      rw [← he]
      refine ds_conn_trans (ih hiA) (ds_move_coord_within C (f A) j ?_ _)
      intro z
      apply safe
      simp [Function.update_of_ne hji.symm,f,hiA]
  have hfin : f (Finset.univ.erase i) = y := by
    funext j
    by_cases hj : j = i
    · subst j; simp [f,hy]
    · simp [f,hj]
  rw [← hfin]
  exact hf _ (by simp)

def dsCube {d : ℕ} (r : ℕ) : Set (Lattice d) :=
  {x | ∀ i, - (r:ℤ) ≤ x i ∧ x i ≤ (r:ℤ)}

theorem ds_cube_compl_connected {d : ℕ} (hd : 2 ≤ d) (r : ℕ)
    {x y : Lattice d} (hx : x ∉ dsCube r) (hy : y ∉ dsCube r) :
    ExternalConnectedIn (dsCube r)ᶜ x y := by
  let v : Lattice d := fun _ => (r:ℤ)+1
  have hV (z : Lattice d) (hz : z ∉ dsCube r) : ExternalConnectedIn (dsCube r)ᶜ z v := by
    have hj : ∃ j, ¬ (-(r:ℤ) ≤ z j ∧ z j ≤ (r:ℤ)) := by
      by_contra! h
      exact hz h
    obtain ⟨j,hj⟩ := hj
    have hi : ∃ i : Fin d, i ≠ j := by
      by_contra! he
      have ha : (⟨0,by omega⟩ : Fin d) = j := he _
      have hb : (⟨1,by omega⟩ : Fin d) = j := he _
      have hh : (0:ℕ) = 1 := congrArg Fin.val (ha.trans hb.symm)
      omega
    obtain ⟨i,hi⟩ := hi
    let w := Function.update z i (v i)
    have ha : ExternalConnectedIn (dsCube r)ᶜ z w := by
      apply ds_move_coord_within
      intro t hbox
      exact hj (by simpa [Function.update_of_ne hi.symm] using hbox j)
    have hb : ExternalConnectedIn (dsCube r)ᶜ w v := by
      apply ds_connect_fixed_coord _ _ _ i (by simp [w])
      intro p hp hpbox
      have hu := (hpbox i).2
      rw [hp] at hu
      simp [w,v] at hu
    exact ds_conn_trans ha hb
  exact ds_conn_trans (hV x hx) (ds_conn_reverse (hV y hy))

theorem ds_connected_lattice {d : ℕ} (hd : 2 ≤ d) (x y : Lattice d) :
    ExternalConnectedIn (∅ : Set (Lattice d))ᶜ x y := by
  let i : Fin d := ⟨0,by omega⟩
  let x' := Function.update x i 1
  let y' := Function.update y i 1
  have hx : ExternalConnectedIn (∅ : Set (Lattice d))ᶜ x x' :=
    ds_move_coord_within _ _ _ (by simp) _
  have hy : ExternalConnectedIn (∅ : Set (Lattice d))ᶜ y y' :=
    ds_move_coord_within _ _ _ (by simp) _
  have hbox (z : Lattice d) : Function.update z i 1 ∉ dsCube 0 := by
    intro h
    have h' := (h i).2
    simp at h'
  have hC : (dsCube (d:=d) 0)ᶜ ⊆ (∅ : Set (Lattice d))ᶜ := by simp
  exact ds_conn_trans hx (ds_conn_trans
    (ds_conn_mono hC (ds_cube_compl_connected hd 0 (hbox x) (hbox y))) (ds_conn_reverse hy))

theorem ds_fill_empty {d : ℕ} (hd : 2 ≤ d) : dsFill (∅ : Set (Lattice d)) = ∅ := by
  ext x
  simp only [mem_empty_iff_false,iff_false]
  rintro (h | h)
  · exact h
  · have hU : (univ : Set (Lattice d)).Finite := h.subset (fun y _ => ds_connected_lattice hd x y)
    have hf := hU.to_subtype
    letI : Finite (Lattice d) := Finite.of_injective (fun y : Lattice d => (⟨y,mem_univ y⟩ : (univ : Set (Lattice d)))) (by
      intro x y h; exact congrArg Subtype.val h)
    let i : Fin d := ⟨0,by omega⟩
    have hh : Finite ℤ := Finite.of_injective (fun a : ℤ => (fun _ : Fin d => a)) (by
      intro a b hab; exact congrFun hab i)
    letI := hh
    exact not_finite ℤ

#print axioms ds_cube_compl_connected
#print axioms ds_fill_empty
end SIR
