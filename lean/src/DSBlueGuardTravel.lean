import DSMetricConstantsExist

noncomputable section
open Classical Set
namespace SIR

theorem ds_costWalk_after_guard_exit {d : ℕ} (O B : Set (Lattice d))
    {x y : Lattice d} (hx : x ∈ B) (hy : y ∉ B) {n : ℕ} (p : DSCostWalk O x n y) :
    ∃ z ∈ dsOuterBoundary B, ∃ m ≤ n, DSCostWalk O z m y := by
  have main (y n) (p : DSCostWalk O x n y) :
      y ∉ B → ∃ z ∈ dsOuterBoundary B, ∃ m ≤ n, DSCostWalk O z m y := by
    induction p with
    | refl => exact fun h => (h hx).elim
    | @step n y z p he ih =>
      intro hz
      by_cases hy : y ∈ B
      · exact ⟨z,⟨hz,y,hy,he⟩,0,by omega,.refl⟩
      · obtain ⟨v,hv,m,hm,hw⟩ := ih hy
        exact ⟨v,hv,m+dsOuterEdgeCost O y z,Nat.add_le_add_right hm _,.step hw he⟩
  exact main y n p hy

theorem ds_costWalk_strip_final_guard {d : ℕ} (O G : Set (Lattice d)) (M : ℕ)
    (hG : ∀ v w, ExternalConnectedIn G v w → dsL1 v w ≤ M)
    {x y : Lattice d} (hx : x ∉ G) {n : ℕ} (p : DSCostWalk O x n y) :
    ∃ z ∉ G, dsL1 z y ≤ M+1 ∧ ∃ m ≤ n, DSCostWalk O x m z := by
  have main (y n) (p : DSCostWalk O x n y) :
      (y ∉ G) ∨
      ∃ z ∉ G, ∃ v ∈ G, ExternalAdjacent z v ∧ ExternalConnectedIn G v y ∧
        ∃ m ≤ n, DSCostWalk O x m z := by
    induction p with
    | refl => exact Or.inl hx
    | @step n y z p he ih =>
      by_cases hz : z ∈ G
      · rcases ih with h | ⟨a,ha,v,hv,hev,hp,m,hm,hw⟩
        · exact Or.inr ⟨y,h,z,hz,he,.refl z hz,n,by omega,p⟩
        · exact Or.inr ⟨a,ha,v,hv,hev,.step hp he hz,m,by omega,hw⟩
      · exact Or.inl hz
  rcases main y n p with h | ⟨z,hz,v,_,hev,hp,m,hm,hw⟩
  · exact ⟨y,h,by simp [ds_l1_self],n,le_rfl,p⟩
  · have h1 := ds_l1_triangle z v y
    rw [ds_adjacent_l1 hev] at h1
    have h2 := hG v y hp
    exact ⟨z,hz,by omega,m,hm,hw⟩

/-- A blue walk cannot cross from the small macro obstacle to a distant
point without paying a long old-metric segment. Both ends of that segment
are outside the older guard, even when the actual endpoint is inside it. -/
theorem ds_blue_macro_crossing_lower {d : ℕ} (a : Lattice d) (R M l : ℕ)
    (O G : Set (Lattice d)) (hG : ∀ v w, ExternalConnectedIn G v w → dsL1 v w ≤ M)
    (hmetric : DSStageMetric O G 2)
    {x y : Lattice d} (hx : x ∈ dsMacroObstacle a R G) (hy : y ∉ dsMacroObstacle a R G)
    (hfar : d*(R+M+2)+(M+1)+2*l ≤ dsL1 a y)
    {n : ℕ} (p : DSCostWalk O x n y) : l ≤ n := by
  obtain ⟨v,hv,m,hm,hw⟩ := ds_costWalk_after_guard_exit O _ hx hy p
  have hv' : DSExteriorPortal ExternalAdjacent (dsMacroObstacle a R G) v :=
    ⟨hv.1,by obtain ⟨z,hz,he⟩ := hv.2; exact ⟨z,hz,Or.inr he⟩⟩
  obtain ⟨hvG,hva⟩ := ds_macro_obstacle_portal_bound a R M G hG hv'
  obtain ⟨z,hzG,hzy,k,hkm,hp⟩ := ds_costWalk_strip_final_guard O G M hG hvG hw
  have hK := (hmetric v hvG z hzG).2 k hp
  have hK' : dsL1 v z ≤ 2*k := by exact_mod_cast hK
  have h1 := ds_l1_triangle a v y
  have h2 := ds_l1_triangle v z y
  omega

#print axioms ds_blue_macro_crossing_lower
end SIR
