import DSDetourWaypoint

noncomputable section
open Classical Set
namespace SIR

def dsNeighborhood {d : ℕ} (W : Set (Lattice d)) (R : ℕ) : Set (Lattice d) :=
  {y | ∃ x ∈ W, dsL1 x y ≤ R}

theorem ds_redWalk_mono {d : ℕ} {V W : Set (Lattice d)} (hVW : V ⊆ W)
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk V x n y) :
    DSRedWalk W x n y := by
  induction p with
  | refl hx => exact .refl (hVW hx)
  | step _ he hz ih => exact .step ih he (hVW hz)

theorem ds_redWalk_start {d : ℕ} {V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk V x n y) : x ∈ V := by
  induction p with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

/-- Replace a reference walk by one avoiding the old red-danger set.
Waypoints are chosen in the old guard complement every q steps. The
replacement stays within a controlled neighborhood of the reference path,
with a cost linear in its length rather than length times component diameter. -/
theorem ds_detour_escort {d : ℕ} (C D W : Set (Lattice d)) (b q J : ℕ)
    (hq : 0 < q) (hbq : b ≤ q)
    (hNear : ∀ a ∈ W, ∃ a' ∉ D, dsL1 a a' ≤ b)
    (hOld : ∀ a ∉ D, ∀ z ∉ D, ∃ m ≤ J*dsL1 a z, DSRedWalk Cᶜ a m z)
    {x y x' y' : Lattice d} (hx' : x' ∉ D) (hy' : y' ∉ D)
    (hxx : dsL1 x x' ≤ b) (hyy : dsL1 y y' ≤ b)
    {n : ℕ} (p : DSRedWalk W x n y) :
    ∃ m ≤ J*(3*n+2*b), DSRedWalk (Cᶜ ∩ dsNeighborhood W (b+J*(q+2*b))) x' m y' := by
  let V := Cᶜ ∩ dsNeighborhood W (b+J*(q+2*b))
  have short (x y x' y' : Lattice d)
      (hx' : x' ∉ D) (hy' : y' ∉ D)
      (hxx : dsL1 x x' ≤ b) (hyy : dsL1 y y' ≤ b)
      (n : ℕ) (hN : n ≤ q) (p : DSRedWalk W x n y) :
      ∃ m ≤ J*(n+2*b), DSRedWalk V x' m y' := by
    have hdist1 := ds_l1_triangle x' x y'
    have hdist2 := ds_l1_triangle x y y'
    have hdist3 := ds_redWalk_l1_le p
    rw [ds_l1_comm x' x] at hdist1
    have hdist : dsL1 x' y' ≤ n+2*b := by omega
    obtain ⟨m,hm,hp⟩ := hOld x' hx' y' hy'
    have hml := hm.trans (Nat.mul_le_mul_left _ hdist)
    have hmb := hml.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hN _))
    have hp' := ds_redWalk_restrict_ball hp hmb
    refine ⟨m,hml,ds_redWalk_mono ?_ hp'⟩
    rintro z ⟨hz,hball⟩
    have hxW := ds_redWalk_start p
    have htriangle := ds_l1_triangle x x' z
    change dsL1 x' z ≤ J*(q+2*b) at hball
    exact ⟨hz,x,hxW,by omega⟩
  have go (n : ℕ) : ∀ (x y x' y' : Lattice d), x' ∉ D → y' ∉ D →
      dsL1 x x' ≤ b → dsL1 y y' ≤ b → DSRedWalk W x n y →
      ∃ m ≤ J*(3*n+2*b), DSRedWalk V x' m y' := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y x' y' hx' hy' hxx hyy p
      by_cases hN : n ≤ q
      · obtain ⟨m,hm,hp⟩ := short x y x' y' hx' hy' hxx hyy n hN p
        exact ⟨m,hm.trans (Nat.mul_le_mul_left _ (by omega)),hp⟩
      · obtain ⟨a,hL,hR⟩ := ds_redWalk_split p q (by omega)
        obtain ⟨a',haD,ha'⟩ := hNear a (ds_redWalk_end hL)
        obtain ⟨j,hj,hp⟩ := short x a x' a' hx' haD hxx ha' q le_rfl hL
        obtain ⟨k,hk,hp'⟩ := ih (n-q) (by omega) a y a' y' haD hy' ha' hyy hR
        refine ⟨j+k,?_,ds_redWalk_append hp hp'⟩
        calc
          _ ≤ J*(q+2*b) + J*(3*(n-q)+2*b) := Nat.add_le_add hj hk
          _ = J*((q+2*b)+(3*(n-q)+2*b)) := (Nat.mul_add _ _ _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact go n x y x' y' hx' hy' hxx hyy p

#print axioms ds_detour_escort
end SIR
