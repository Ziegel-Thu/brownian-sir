import DSSuccessorLocalPair

noncomputable section
open Classical Set
namespace SIR

def dsMacroObstacle {d : ℕ} (a : Lattice d) (R : ℕ) (G : Set (Lattice d)) : Set (Lattice d) :=
  {x | ExternalConnectedIn (dsBoxRegion a R ∪ G) a x}

theorem ds_macro_portal_to_gate {d : ℕ} {a x : Lattice d} {R : ℕ} {G : Set (Lattice d)}
    (h : DSExteriorPortal ExternalAdjacent (dsMacroObstacle a R G) x) :
    x ∈ dsMacroGate a R G := by
  rcases h with ⟨hx,y,hy,he⟩
  exact ⟨hx,y,hy,he.elim ds_adjacent_symm id⟩

theorem ds_macro_obstacle_portal_bound {d : ℕ} (a : Lattice d) (R M : ℕ) (G : Set (Lattice d))
    (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M)
    {x : Lattice d} (hx : DSExteriorPortal ExternalAdjacent (dsMacroObstacle a R G) x) :
    x ∉ G ∧ dsL1 a x ≤ d*(R+M+2) := by
  obtain ⟨hxG,hxBox,_⟩ := ds_macroGate_band a R G M hG (ds_macro_portal_to_gate hx)
  rw [ds_boxRegion_eq] at hxBox
  exact ⟨hxG,ds_l1_le_of_in_box hxBox⟩

/-- An actual red portal repair for the small obstacle with enlarged
old-guard boundary. All new danger near the repair corridor must be
inside the prescribed small cube. -/
theorem ds_macro_obstacle_red_repair {d : ℕ} (hd : 2 ≤ d) (a : Lattice d)
    (P M : ℕ) (O O' G : Set (Lattice d))
    (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M)
    (hOld : DSStageMetric O G 2)
    (hNew : ∀ z, z ∈ dsBoxRegion a (P+14*(M+1)+M+2) → z ∈ O' → z ∉ O →
      z ∈ dsBoxRegion a P)
    {x y : Lattice d}
    (hx : DSExteriorPortal ExternalAdjacent (dsMacroObstacle a (P+7*(M+1)) G) x)
    (hy : DSExteriorPortal ExternalAdjacent (dsMacroObstacle a (P+7*(M+1)) G) y) :
    ∃ n ≤ 2*(3*(4*(P+7*(M+1)+1)*(d+1)+2*(d*(M+1)))+2*(M+1)),
      DSRedWalk O'ᶜ x n y := by
  let R := P+7*(M+1)
  have hOld' (x) (hx : x ∉ G) (y) (hy : y ∉ G) :
      ∃ n ≤ 2*dsL1 x y, DSRedWalk Oᶜ x n y := by
    obtain ⟨n,hn,hle⟩ := (hOld x hx y hy).1
    exact ⟨n,by exact_mod_cast hle,hn⟩
  obtain ⟨n,hn,hp⟩ := ds_macroGate_red_detours hd a R M 2 O G hG hOld'
    (ds_macro_portal_to_gate hx) (ds_macro_portal_to_gate hy)
  refine ⟨n,hn,ds_redWalk_mono ?_ hp⟩
  rintro z ⟨hz, hzB, i, hi⟩ hzO
  have hK : (M+1)+2*(3*(M+1)) = 7*(M+1) := by omega
  have hBox : z ∈ dsBoxRegion a (P+14*(M+1)+M+2) := by
    rw [show P+14*(M+1)+M+2 = R+M+2+((M+1)+2*(3*(M+1))) by dsimp [R]; omega]
    exact hzB
  have hnew := hNew z hBox hzO hz
  have hh := hnew i
  rw [hK] at hi
  dsimp [R] at hi
  omega

#print axioms ds_macro_obstacle_portal_bound
#print axioms ds_macro_obstacle_red_repair
end SIR
