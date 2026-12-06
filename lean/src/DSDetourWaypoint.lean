import DSDetourBuffered

noncomputable section
open Classical Set
namespace SIR

theorem ds_l1_update {d : ℕ} (x : Lattice d) (i : Fin d) (u : ℤ) :
    dsL1 x (Function.update x i u) = (u-x i).natAbs := by
  unfold dsL1
  rw [Finset.sum_eq_single i]
  · simp [← Int.natAbs_neg (x i-u),neg_sub]
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- Every point is within r+1 of an exterior point when NN components of
D have diameter at most r. This supplies actual exterior waypoints even
if the intended reference route runs through older obstacles. -/
theorem ds_nearby_exterior {d : ℕ} (hd : 1 ≤ d) (D : Set (Lattice d)) (r : ℕ)
    (hdiam : ∀ x y, ExternalConnectedIn D x y → dsL1 x y ≤ r) (x : Lattice d) :
    ∃ y ∉ D, dsL1 x y ≤ r+1 := by
  by_contra! hn
  let i : Fin d := ⟨0,by omega⟩
  let z := x i + (r:ℤ) + 1
  have hz : z ≥ x i := by dsimp [z]; omega
  have hf (u) (hu : min (x i) z ≤ u) (hu' : u ≤ max (x i) z) :
      Function.update x i u ∈ D := by
    by_contra h
    have := hn _ h
    rw [ds_l1_update] at this
    simp [min_eq_left hz,max_eq_right hz] at hu hu'
    dsimp [z] at hu'
    omega
  have p := ds_redWalk_update x i z hf
  have hpath (x y : Lattice d) (n) (p : DSRedWalk D x n y) : ExternalConnectedIn D x y := by
    induction p with
    | refl hx => exact .refl x hx
    | step _ he hy ih => exact .step ih he hy
  have h := hdiam _ _ (hpath _ _ _ p)
  rw [ds_l1_update] at h
  dsimp [z] at h
  omega

theorem ds_redWalk_split {d : ℕ} {W : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk W x n y) (m : ℕ) (hm : m ≤ n) :
    ∃ z, DSRedWalk W x m z ∧ DSRedWalk W z (n-m) y := by
  induction p with
  | refl hx =>
    have hm' : m = 0 := by omega
    subst m
    exact ⟨x,.refl hx,.refl hx⟩
  | @step n y z p he hz ih =>
    by_cases h : m ≤ n
    · obtain ⟨v,hp,hq⟩ := ih h
      have hcalc : n+1-m = n-m+1 := by omega
      exact ⟨v,hp,hcalc ▸ .step hq he hz⟩
    · have hm' : m = n+1 := by omega
      subst m
      exact ⟨z,.step p he hz,by simpa using DSRedWalk.refl hz⟩

theorem ds_redWalk_l1_le {d : ℕ} {W : Set (Lattice d)}
    {x y : Lattice d} {m : ℕ} (hw : DSRedWalk W x m y) : dsL1 x y ≤ m := by
  induction hw with
  | refl _ => rw [ds_l1_self]
  | @step m u v _ he _ ih => exact (ds_l1_triangle x u v).trans (by
      rw [ds_adjacent_l1 he]
      omega)

theorem ds_redWalk_restrict_ball {d : ℕ} {W : Set (Lattice d)}
    {x y : Lattice d} {n R : ℕ} (p : DSRedWalk W x n y) (hR : n ≤ R) :
    DSRedWalk (W ∩ dsBall R x) x n y := by
  induction p with
  | refl hx => exact .refl ⟨hx,by simp [dsBall,ds_l1_self]⟩
  | step p he hz ih =>
    exact .step (ih (Nat.le_succ _ |>.trans hR)) he
      ⟨hz,(ds_redWalk_l1_le (.step p he hz)).trans hR⟩

#print axioms ds_nearby_exterior
#print axioms ds_redWalk_split
#print axioms ds_redWalk_restrict_ball
end SIR
