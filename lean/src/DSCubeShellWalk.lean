import DSRedWalkGeometry

noncomputable section
open Classical Set
namespace SIR

def dsBoxRegion {d : ℕ} (a : Lattice d) (R : ℕ) : Set (Lattice d) :=
  {x | ∀ i, a i - (R:ℤ) ≤ x i ∧ x i ≤ a i + (R:ℤ)}

def dsBoxShell {d : ℕ} (a : Lattice d) (R : ℕ) : Set (Lattice d) :=
  {x ∈ dsBoxRegion a R | ∃ i, x i = a i - (R:ℤ) ∨ x i = a i + (R:ℤ)}

theorem ds_shell_to_corner {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (R : ℕ)
    {x : Lattice d} (hx : x ∈ dsBoxShell a R) :
    ∃ n ≤ 2*R*(d+1), DSRedWalk (dsBoxShell a R) x n (fun j => a j + R) := by
  obtain ⟨hx,i,hi⟩ := hx
  let W := dsBoxShell a R
  let f (s : Finset (Fin d)) : Lattice d := fun j =>
    if j ≠ i ∧ j ∈ s then a j + R else x j
  have hfx (s) : f s ∈ W := by
    refine ⟨?_,i,?_⟩
    · intro j
      by_cases h : j ≠ i ∧ j ∈ s
      · simp [f,h] <;> omega
      · simpa [f,h] using hx j
    · simpa [f] using hi
  have hwalk (s : Finset (Fin d)) : ∃ n ≤ 2*R*s.card, DSRedWalk W x n (f s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : f ∅ = x := by ext j; simp [f]
      rw [he]
      exact ⟨0,by simp,.refl (he ▸ hfx ∅)⟩
    | @insert j s hjs ih =>
      obtain ⟨n,hn,hp⟩ := ih
      by_cases he : j = i
      · have hh : f (insert j s) = f s := by
          subst j
          ext k
          by_cases hk : k = i <;> simp [f,hk]
        rw [hh]
        exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.subset_insert _ _))),hp⟩
      · let v := a j + (R:ℤ)
        have hupdate : Function.update (f s) j v = f (insert j s) := by
          ext k
          by_cases hk : k = j
          · subst k
            simp [f,he,v]
          · simp [Function.update_of_ne hk,f,hk]
        have hjval : f s j = x j := by simp [f,hjs]
        have hseg : ∀ w, min (f s j) v ≤ w → w ≤ max (f s j) v →
            Function.update (f s) j w ∈ W := by
          intro w hw hw'
          have hbox := (hfx s).1
          refine ⟨?_,i,?_⟩
          · intro k
            by_cases hk : k = j
            · subst k
              simp only [Function.update_self]
              have hb := hbox j
              dsimp [v] at hw hw'
              omega
            · simpa [Function.update_of_ne hk] using hbox k
          · simpa [Function.update_of_ne (Ne.symm he),f] using hi
        have hlen : (v - f s j).natAbs ≤ 2*R := by
          have hj := hx j
          rw [hjval]
          dsimp [v]
          omega
        refine ⟨n+(v-f s j).natAbs,?_,hupdate ▸ ds_redWalk_append hp (ds_redWalk_update _ _ _ hseg)⟩
        rw [Finset.card_insert_of_notMem hjs, Nat.mul_succ]
        exact Nat.add_le_add hn hlen
  obtain ⟨n,hn,hp⟩ := hwalk Finset.univ
  let y := f Finset.univ
  let u := a i + (R:ℤ)
  let i0 : Fin d := ⟨0,by omega⟩
  let i1 : Fin d := ⟨1,by omega⟩
  have hj : ∃ j : Fin d, j ≠ i := by
    by_cases he : i0 = i
    · refine ⟨i1,?_⟩
      intro hi
      have hf := congrArg Fin.val (hi.trans he.symm)
      exact (by decide : (1:ℕ) ≠ 0) hf
    · exact ⟨i0,he⟩
  obtain ⟨j,hji⟩ := hj
  have hyj : y j = a j + R := by simp [y,f,hji]
  have hy : y ∈ dsBoxRegion a R := (hfx Finset.univ).1
  have hseg : ∀ w, min (y i) u ≤ w → w ≤ max (y i) u →
      Function.update y i w ∈ W := by
    intro w hw hw'
    refine ⟨?_,j,Or.inr (by rwa [Function.update_of_ne hji])⟩
    intro k
    by_cases hk : k = i
    · subst k
      simp only [Function.update_self]
      have hb := hy i
      dsimp [u] at hw hw'
      omega
    · simpa [Function.update_of_ne hk] using hy k
  have hlast : Function.update y i u = (fun j => a j + R) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [u]
    · simp [Function.update_of_ne hj,y,f,hj]
  have hlen : (u-y i).natAbs ≤ 2*R := by
    have h := hy i
    dsimp [u]
    omega
  refine ⟨n+(u-y i).natAbs,?_,hlast ▸ ds_redWalk_append hp (ds_redWalk_update _ _ _ hseg)⟩
  rw [Nat.mul_succ]
  simpa using Nat.add_le_add hn hlen

theorem ds_shell_walk {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (R : ℕ)
    {x y : Lattice d} (hx : x ∈ dsBoxShell a R) (hy : y ∈ dsBoxShell a R) :
    ∃ n ≤ 4*R*(d+1), DSRedWalk (dsBoxShell a R) x n y := by
  obtain ⟨n,hn,hp⟩ := ds_shell_to_corner hd a R hx
  obtain ⟨m,hm,hq⟩ := ds_shell_to_corner hd a R hy
  refine ⟨n+m,?_,ds_redWalk_append hp (ds_redWalk_reverse hq)⟩
  have := Nat.add_le_add hn hm
  convert this using 1 <;> ring

#print axioms ds_shell_walk
end SIR
