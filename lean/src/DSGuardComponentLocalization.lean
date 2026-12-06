import DSAnnularFilledStarBounds

noncomputable section
open Classical Set
namespace SIR

/-- A filled scale component cannot move between distinct center
neighborhoods if both the old filled components and the enclosing boxes
are small compared with the next spacing. -/
theorem ds_guard_component_local {d : ℕ} {I : Type*} (O G : Set (Lattice d))
    (a : I → Lattice d) (R M Q : ℕ)
    (hsub : G ⊆ O ∪ ⋃ i, dsBoxRegion (a i) R)
    (hold : ∀ x y, DSPathIn DSStarAdjacent O x y → dsL1 x y ≤ M)
    (hsep : ∀ i j, i ≠ j → Q < dsL1 (a i) (a j))
    (hsize : M+2*d+2*(d*R) ≤ Q)
    {i : I} {x y : Lattice d} (hx : x ∈ dsBoxRegion (a i) R)
    (hy : DSPathIn DSStarAdjacent G x y) :
    dsL1 (a i) y ≤ d*R+M+d := by
  have hr (i) (x) (h : x ∈ dsBoxRegion (a i) R) : dsL1 (a i) x ≤ d*R := by
    rw [ds_boxRegion_eq] at h
    exact ds_l1_le_of_in_box h
  have hs (i j) (hne : i ≠ j) (v) (hv : v ∈ dsBoxRegion (a i) R)
      (w) (hw : w ∈ dsBoxRegion (a j) R) : M+2*d < dsL1 v w := by
    have h₁ := hr i v hv
    have h₂ := hr j w hw
    have h₃ := ds_l1_triangle (a i) v (a j)
    have h₄ := ds_l1_triangle v w (a j)
    rw [ds_l1_comm w (a j)] at h₄
    have h₅ := hsep i j hne
    omega
  rcases dsPathIn_attached_island DSStarAdjacent d M O
    (fun i => dsBoxRegion (a i) R) (fun _ _ => ds_star_l1) hold hs i hx
    (ds_path_mono hsub hy) with hp | ⟨z,hz,w,he,hp⟩
  · have ht := hr i y hp
    omega
  · have h₁ := hr i z hz
    have h₂ := ds_star_l1 he
    have h₃ := hold w y hp
    have h₄ := ds_l1_triangle (a i) z y
    have h₅ := ds_l1_triangle z w y
    omega

theorem ds_guard_component_cannot_switch {d : ℕ} {I : Type*} (O G : Set (Lattice d))
    (a : I → Lattice d) (R M Q : ℕ)
    (hsub : G ⊆ O ∪ ⋃ i, dsBoxRegion (a i) R)
    (hold : ∀ x y, DSPathIn DSStarAdjacent O x y → dsL1 x y ≤ M)
    (hsep : ∀ i j, i ≠ j → Q < dsL1 (a i) (a j))
    (hsize : M+2*d+2*(d*R) ≤ Q)
    {i j : I} {x y : Lattice d} (hx : x ∈ dsBoxRegion (a i) R)
    (hy : y ∈ dsBoxRegion (a j) R) (hp : DSPathIn DSStarAdjacent G x y) :
    i = j := by
  by_contra hn
  have h₁ := ds_guard_component_local O G a R M Q hsub hold hsep hsize hx hp
  rw [ds_boxRegion_eq] at hy
  have h₂ := ds_l1_le_of_in_box hy
  have h₃ := ds_l1_triangle (a i) y (a j)
  rw [ds_l1_comm y (a j)] at h₃
  have h₄ := hsep i j hn
  omega

#print axioms ds_guard_component_cannot_switch
end SIR
