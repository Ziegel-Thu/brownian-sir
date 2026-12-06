import DSCutGridWeight

noncomputable section
open Classical Set
namespace SIR

theorem ds_connected_word_zero {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (h : ExternalConnectedIn C x y) (W : Lattice d → DSGridStep d → ZMod 2)
    (hW : ∀ z a, z ∈ C → dsGridMove z a ∈ C → W z a = 0) :
    ∃ w, dsGridRun x w = y ∧ dsGridWeight W x w = 0 := by
  induction h with
  | refl hx => exact ⟨[], rfl, rfl⟩
  | @step v w h hu hw ih =>
    obtain ⟨l,hl,hlW⟩ := ih
    obtain ⟨a,ha⟩ := ds_gridAdjacent_is_move v w hu
    have hv : v ∈ C := by cases h <;> assumption
    refine ⟨l ++ [a], ?_, ?_⟩
    · simpa [ds_gridRun_append,hl,dsGridRun] using ha
    · simp [ds_gridWeight_append,hl,hlW,dsGridWeight,hW v a hv (ha ▸ hw)]

theorem ds_exposedBoundary_starConnected {d : ℕ} (U : Set (Lattice d))
    (hU : ∀ x ∈ U, ∀ y ∈ U, ExternalConnectedIn U x y)
    (hC : ∀ x ∈ Uᶜ, ∀ y ∈ Uᶜ, ExternalConnectedIn Uᶜ x y)
    {a b : Lattice d} (ha : a ∈ dsExposedBoundary U) (hb : b ∈ dsExposedBoundary U) :
    DSPathIn DSStarAdjacent (dsExposedBoundary U) a b := by
  let V := {y | DSPathIn DSStarAdjacent (dsExposedBoundary U) a y}
  let W := dsGridCutWeight U V
  by_contra hn
  obtain ⟨haU,c,hc,hac⟩ := ha
  obtain ⟨hbU,e,he,hbe⟩ := hb
  obtain ⟨i,hi⟩ := ds_gridAdjacent_is_move a c hac
  obtain ⟨j,hj⟩ := ds_gridAdjacent_is_move e b (ds_adjacent_symm hbe)
  have hv : a ∈ V := DSPathIn.refl ⟨haU,c,hc,hac⟩
  have hw₁ : W a i = 1 := by
    simp [W,dsGridCutWeight,dsCrossesCut,dsCutOutside,hi,haU,hc,hv]
  have hbV : b ∉ V := hn
  have hw₂ : W e j = 0 := by
    simp [W,dsGridCutWeight,dsCrossesCut,dsCutOutside,hj,he,hbU,hbV]
  obtain ⟨l,hl,hlW⟩ := ds_connected_word_zero (hC c hc e he) W (by
    intro z s hz hs
    change z ∉ U at hz
    change dsGridMove z s ∉ U at hs
    simp [W,dsGridCutWeight,dsCrossesCut,hz,hs])
  obtain ⟨r,hr,hrW⟩ := ds_connected_word_zero (hU b hbU a haU) W (by
    intro z s hz hs
    simp [W,dsGridCutWeight,dsCrossesCut,hz,hs])
  have hclosed : dsGridRun a (i :: (l ++ j :: r)) = a := by
    simp [dsGridRun,hi,ds_gridRun_append,hl,hj,hr]
  have hzero := ds_gridClosed_weight_zero W (ds_square_cut_weight U a)
    (ds_gridCutWeight_opp U V) a (i :: (l ++ j :: r)) hclosed
  have h1 : (1 : ZMod 2) = 0 := by
    simpa [dsGridWeight,hi,ds_gridWeight_append,hl,hlW,hj,hrW,hw₁,hw₂] using hzero
  exact one_ne_zero h1

#print axioms ds_connected_word_zero
#print axioms ds_exposedBoundary_starConnected
end SIR
