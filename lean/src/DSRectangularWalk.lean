import DSDetourEscort

noncomputable section
open Classical Set
namespace SIR

def dsCoordinateInterval {d : ℕ} (x y : Lattice d) : Set (Lattice d) :=
  {z | ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)}

theorem ds_rectangular_walk {d : ℕ} (x y : Lattice d) :
    DSRedWalk (dsCoordinateInterval x y) x (dsL1 x y) y := by
  let W := dsCoordinateInterval x y
  let f (s : Finset (Fin d)) : Lattice d := fun i => if i ∈ s then y i else x i
  let l (s : Finset (Fin d)) := ∑ i ∈ s, (x i-y i).natAbs
  have hf (s) : f s ∈ W := by
    intro i
    by_cases hi : i ∈ s <;> simp [f,hi,min_le_left,min_le_right,le_max_left,le_max_right]
  have p (s) : DSRedWalk W x (l s) (f s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : f ∅ = x := by ext j; simp [f]
      have hx : x ∈ W := by intro i; exact ⟨min_le_left ..,le_max_left ..⟩
      simpa [l,he] using DSRedWalk.refl hx
    | @insert i s hi ih =>
      have hs : f s i = x i := by simp [f,hi]
      have he : Function.update (f s) i (y i) = f (insert i s) := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [f]
        · simp [f,hj]
      have hseg (u) (hu : min (f s i) (y i) ≤ u) (hu' : u ≤ max (f s i) (y i)) :
          Function.update (f s) i u ∈ W := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [hs] at hu hu'
          simpa using And.intro hu hu'
        · simpa [Function.update_of_ne hj] using hf s j
      have hp := ds_redWalk_append ih (ds_redWalk_update (f s) i (y i) hseg)
      have hl : l s + (y i-f s i).natAbs = l (insert i s) := by
        simp only [l,Finset.sum_insert hi,hs]
        rw [← Int.natAbs_neg (y i-x i),neg_sub,add_comm]
      exact he ▸ hl ▸ hp
  have hy : f Finset.univ = y := by ext j; simp [f]
  simpa [l,dsL1,hy] using p Finset.univ

theorem ds_shell_band_to_shell {d : ℕ} (a : Lattice d) (R B : ℕ)
    {x : Lattice d} (hx : x ∈ dsBoxRegion a (R+B)) (hx' : ∃ i, a i + R ≤ x i ∨ x i ≤ a i-R) :
    ∃ y ∈ dsBoxShell a R, ∃ n ≤ d*B,
      DSRedWalk {z ∈ dsBoxRegion a (R+B) | ∃ i, a i+R ≤ z i ∨ z i ≤ a i-R} x n y := by
  let y : Lattice d := fun i => max (a i-(R:ℤ)) (min (a i+R) (x i))
  have hyBox : y ∈ dsBoxRegion a R := by
    intro i
    dsimp [y]
    omega
  obtain ⟨i,hi⟩ := hx'
  have hi_eq : y i = a i+(R:ℤ) ∨ y i = a i-(R:ℤ) := by
    dsimp [y]
    omega
  have hn : dsL1 x y ≤ d*B := by
    calc
      _ ≤ ∑ _i : Fin d, B := by
        apply Finset.sum_le_sum
        intro j _
        have hh := hx j
        dsimp [y]
        omega
      _ = _ := by simp
  refine ⟨y,⟨hyBox,i,hi_eq.symm⟩,_,hn,ds_redWalk_mono ?_ (ds_rectangular_walk x y)⟩
  intro z hz
  constructor
  · intro j
    have h := hz j
    have h₁ := hx j
    have h₂ := hyBox j
    omega
  · refine ⟨i,?_⟩
    have h := hz i
    have h₂ := hyBox i
    dsimp [y] at h
    omega

theorem ds_shell_band_walk {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (R B : ℕ)
    {x y : Lattice d}
    (hx : x ∈ dsBoxRegion a (R+B)) (hx' : ∃ i, a i+R ≤ x i ∨ x i ≤ a i-R)
    (hy : y ∈ dsBoxRegion a (R+B)) (hy' : ∃ i, a i+R ≤ y i ∨ y i ≤ a i-R) :
    ∃ n ≤ 4*R*(d+1)+2*(d*B),
      DSRedWalk {z ∈ dsBoxRegion a (R+B) | ∃ i, a i+R ≤ z i ∨ z i ≤ a i-R} x n y := by
  obtain ⟨u,hu,m,hm,hmW⟩ := ds_shell_band_to_shell a R B hx hx'
  obtain ⟨v,hv,n,hn,hnW⟩ := ds_shell_band_to_shell a R B hy hy'
  obtain ⟨k,hk,hkW⟩ := ds_shell_walk hd a R hu hv
  have hs : dsBoxShell a R ⊆ {z ∈ dsBoxRegion a (R+B) | ∃ i, a i+R ≤ z i ∨ z i ≤ a i-R} := by
    rintro z ⟨hz,i,hi⟩
    exact ⟨ds_boxRegion_mono a (by omega) hz,i,hi.elim
      (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))⟩
  exact ⟨(m+k)+n, by omega, ds_redWalk_append
    (ds_redWalk_append hmW (ds_redWalk_mono hs hkW)) (ds_redWalk_reverse hnW)⟩

#print axioms ds_rectangular_walk
#print axioms ds_shell_band_walk
end SIR
