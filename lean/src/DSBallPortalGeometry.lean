import DSSeparatedBallFill

noncomputable section
open Classical Set
namespace SIR

theorem ds_l1_update_outward {d : ℕ} (a x : Lattice d) (i : Fin d) (u : ℤ)
    (h : (a i-x i).natAbs ≤ (a i-u).natAbs) :
    dsL1 a x ≤ dsL1 a (Function.update x i u) := by
  apply Finset.sum_le_sum
  intro j _
  change (a j-x j).natAbs ≤ (a j-(Function.update x i u) j).natAbs
  by_cases he : j=i
  · subst j
    simpa using h
  · simp [Function.update_of_ne he]

theorem ds_ball_portal_exact {d : ℕ} (a : Lattice d) (r : ℕ) {x : Lattice d}
    (hx : DSExteriorPortal ExternalAdjacent (dsBall r a) x) :
    dsL1 a x = r+1 := by
  obtain ⟨hn,y,hy,he⟩ := hx
  have he' := he.elim id ds_adjacent_symm
  have hh := ds_l1_triangle a y x
  rw [ds_adjacent_l1 (ds_adjacent_symm he')] at hh
  change ¬ dsL1 a x ≤ r at hn
  change dsL1 a y ≤ r at hy
  omega

theorem ds_ball_portal_shell_walk {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (r : ℕ)
    {x : Lattice d} (hx : DSExteriorPortal ExternalAdjacent (dsBall r a) x) :
    ∃ y ∈ dsBoxShell a (r+1), ∃ n ≤ 2*(r+1),
      DSRedWalk ((dsBall r a)ᶜ ∩ dsBoxRegion a (r+1)) x n y := by
  have hdist := ds_ball_portal_exact a r hx
  have hbox : x ∈ dsBoxRegion a (r+1) := by
    rw [ds_boxRegion_eq]
    exact ds_l1_mem_box _ _ _ hdist.le
  let i : Fin d := ⟨0,by omega⟩
  let u : ℤ := if a i ≤ x i then a i + (r+1:ℕ) else a i - (r+1:ℕ)
  let y := Function.update x i u
  have hu : u = a i+(r+1:ℕ) ∨ u = a i-(r+1:ℕ) := by dsimp [u]; split <;> simp
  have hsafe (w : ℤ) (hw : min (x i) u ≤ w) (hw' : w ≤ max (x i) u) :
      Function.update x i w ∈ (dsBall r a)ᶜ ∩ dsBoxRegion a (r+1) := by
    have hx' := hbox i
    have hclose : (a i-x i).natAbs ≤ (a i-w).natAbs := by
      dsimp [u] at hw hw'
      by_cases h : a i ≤ x i <;> simp [h] at hw hw' <;> omega
    refine ⟨?_,?_⟩
    · have hh := ds_l1_update_outward a x i w hclose
      change ¬ dsL1 a (Function.update x i w) ≤ r
      omega
    · intro j
      by_cases hj : j=i
      · subst j
        simp only [Function.update_self]
        omega
      · simpa [Function.update_of_ne hj] using hbox j
  have hy : y ∈ dsBoxRegion a (r+1) := (hsafe u (min_le_right ..) (le_max_right ..)).2
  have hlen : (u-x i).natAbs ≤ 2*(r+1) := by have hh := hbox i; omega
  exact ⟨y,⟨hy,i,by simpa [y,or_comm] using hu⟩,_,hlen,ds_redWalk_update x i u hsafe⟩

theorem ds_ball_portal_detour {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (r : ℕ)
    {x y : Lattice d}
    (hx : DSExteriorPortal ExternalAdjacent (dsBall r a) x)
    (hy : DSExteriorPortal ExternalAdjacent (dsBall r a) y) :
    ∃ n ≤ 4*(r+1)*(d+2), DSRedWalk ((dsBall r a)ᶜ ∩ dsBoxRegion a (r+1)) x n y := by
  obtain ⟨u,hu,l,hl,hl'⟩ := ds_ball_portal_shell_walk hd a r hx
  obtain ⟨v,hv,m,hm,hm'⟩ := ds_ball_portal_shell_walk hd a r hy
  obtain ⟨k,hk,hk'⟩ := ds_shell_walk hd a (r+1) hu hv
  have hs : dsBoxShell a (r+1) ⊆ (dsBall r a)ᶜ ∩ dsBoxRegion a (r+1) := by
    rintro z ⟨hz,i,hi⟩
    refine ⟨?_,hz⟩
    have h := ds_l1_coordinate a z i
    change ¬ dsL1 a z ≤ r
    rcases hi with hi | hi <;> omega
  refine ⟨(l+k)+m,?_,ds_redWalk_append (ds_redWalk_append hl' (ds_redWalk_mono hs hk'))
    (ds_redWalk_reverse hm')⟩
  calc
    _ ≤ (2*(r+1)+4*(r+1)*(d+1))+2*(r+1) := Nat.add_le_add (Nat.add_le_add hl hk) hm
    _ = _ := by ring

#print axioms ds_ball_portal_exact
#print axioms ds_ball_portal_detour
end SIR
