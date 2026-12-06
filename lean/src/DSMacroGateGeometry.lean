import DSRectangularWalk

noncomputable section
open Classical Set
namespace SIR

theorem ds_union_component_near_base {d : ℕ} (B D : Set (Lattice d)) (r : ℕ)
    (hD : ∀ q x, ExternalConnectedIn D q x → dsL1 q x ≤ r)
    {a x : Lattice d} (ha : a ∈ B) (p : ExternalConnectedIn (B ∪ D) a x) :
    ∃ y ∈ B, dsL1 y x ≤ r+1 := by
  have hp (x) (p : ExternalConnectedIn (B ∪ D) a x) :
      x ∈ B ∨ ∃ y ∈ B, ∃ z ∈ D, ExternalAdjacent y z ∧ ExternalConnectedIn D z x := by
    induction p with
    | refl _ => exact Or.inl ha
    | step p he hx ih =>
      rcases hx with hb | hd
      · exact Or.inl hb
      · rcases ih with hb | ⟨y,hy,z,hz,h0,pp⟩
        · exact Or.inr ⟨_,hb,_,hd,he,.refl _ hd⟩
        · exact Or.inr ⟨y,hy,z,hz,h0,.step pp he hd⟩
  rcases hp x p with hx | ⟨y,hy,z,_,he,hp⟩
  · exact ⟨x,hx,by simp [ds_l1_self]⟩
  · have hh := ds_l1_triangle y z x
    rw [ds_adjacent_l1 he] at hh
    exact ⟨y,hy,by have := hD z x hp; omega⟩

theorem ds_l1_coordinate {d : ℕ} (a x : Lattice d) (i : Fin d) :
    (a i-x i).natAbs ≤ dsL1 a x :=
  Finset.single_le_sum (f := fun j => (a j-x j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem ds_boxRegion_near {d : ℕ} {a x y : Lattice d} {R k : ℕ}
    (hx : x ∈ dsBoxRegion a R) (hxy : dsL1 x y ≤ k) :
    y ∈ dsBoxRegion a (R+k) := by
  intro i
  have h₁ := hx i
  have hh := (ds_l1_coordinate x y i).trans hxy
  omega

def dsMacroGate {d : ℕ} (a : Lattice d) (R : ℕ) (D : Set (Lattice d)) : Set (Lattice d) :=
  dsOuterBoundary {y | ExternalConnectedIn (dsBoxRegion a R ∪ D) a y}

theorem ds_macroGate_band {d : ℕ} (a : Lattice d) (R : ℕ)
    (D : Set (Lattice d)) (r : ℕ)
    (hD : ∀ q x, ExternalConnectedIn D q x → dsL1 q x ≤ r)
    {x : Lattice d} (hx : x ∈ dsMacroGate a R D) :
    x ∉ D ∧ x ∈ dsBoxRegion a (R+r+2) ∧
      ∃ i, a i+(R+1:ℕ) ≤ x i ∨ x i ≤ a i-(R+1:ℕ) := by
  obtain ⟨hn,y,hy,he⟩ := hx
  have ah : a ∈ dsBoxRegion a R := by intro i; omega
  obtain ⟨z,hz,hdy⟩ := ds_union_component_near_base _ _ _ hD ah hy
  have hyBall := ds_boxRegion_near hz hdy
  have hxBall := ds_box_exit a (R+(r+1)) hyBall he
  have hno : x ∉ dsBoxRegion a R ∪ D :=
    fun h => hn (ExternalConnectedIn.step hy he h)
  refine ⟨fun h => hno (Or.inr h),by simpa only [show R+(r+1)+1 = R+r+2 by omega] using hxBall,?_⟩
  have hc : x ∉ dsBoxRegion a R := fun h => hno (Or.inl h)
  change ¬ ∀ i, _ at hc
  push_neg at hc
  obtain ⟨i,hi⟩ := hc
  exact ⟨i,by omega⟩

/-- The actual exterior boundary of the merged cube/old-guard component
has linear red detours. Routes avoid the old danger set and an explicit
inner cube, and stay within an explicit outer cube. -/
theorem ds_macroGate_red_detours {d : ℕ} (hd : 2 ≤ d) (a : Lattice d) (R r J : ℕ)
    (C D : Set (Lattice d))
    (hD : ∀ q x, ExternalConnectedIn D q x → dsL1 q x ≤ r)
    (hOld : ∀ x ∉ D, ∀ y ∉ D, ∃ m ≤ J*dsL1 x y, DSRedWalk Cᶜ x m y)
    {x y : Lattice d} (hx : x ∈ dsMacroGate a R D) (hy : y ∈ dsMacroGate a R D) :
    let K := (r+1) + J*(3*(r+1))
    let n := 4*(R+1)*(d+1)+2*(d*(r+1))
    ∃ m ≤ J*(3*n+2*(r+1)),
      DSRedWalk (Cᶜ ∩ {z ∈ dsBoxRegion a (R+r+2+K) |
        ∃ i, a i + (R+1:ℕ) ≤ z i + K ∨ z i ≤ a i - (R+1:ℕ) + K}) x m y := by
  dsimp only
  obtain ⟨hxD,hxB,hxI⟩ := ds_macroGate_band a R D r hD hx
  obtain ⟨hyD,hyB,hyI⟩ := ds_macroGate_band a R D r hD hy
  let W := {z ∈ dsBoxRegion a (R+1+(r+1)) |
    ∃ i, a i+(R+1:ℕ) ≤ z i ∨ z i ≤ a i-(R+1:ℕ)}
  have he : R+r+2 = R+1+(r+1) := by omega
  rw [he] at hxB hyB
  obtain ⟨n,hn,hp⟩ := ds_shell_band_walk hd a (R+1) (r+1) hxB hxI hyB hyI
  obtain ⟨m,hm,hmP⟩ := ds_detour_escort C D W (r+1) (r+1) J (by omega) le_rfl
    (fun z _ => ds_nearby_exterior (by omega) D r hD z) hOld hxD hyD
    (by simp [ds_l1_self]) (by simp [ds_l1_self]) hp
  refine ⟨m,hm.trans (Nat.mul_le_mul_left _ (by omega)),ds_redWalk_mono ?_ hmP⟩
  rintro z ⟨hz,v,⟨hv,hi⟩,hvz⟩
  have hK : dsL1 v z ≤ (r+1)+J*(3*(r+1)) := by simpa only [show (r+1)+2*(r+1) = 3*(r+1) by omega] using hvz
  have hbox := ds_boxRegion_near hv hK
  refine ⟨hz,?_,?_⟩
  · simpa only [show R+1+(r+1) = R+r+2 by omega] using hbox
  · obtain ⟨i,hi⟩ := hi
    have hcoord := (ds_l1_coordinate v z i).trans hK
    exact ⟨i,by omega⟩

#print axioms ds_macroGate_red_detours
end SIR
