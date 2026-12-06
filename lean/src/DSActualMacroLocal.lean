import DSActualSuccessorBuilder

noncomputable section
open Classical Set
namespace SIR

theorem ds_macro_obstacle_mono {d : ℕ} (a : Lattice d) (G : Set (Lattice d)) :
    Monotone (fun R => dsMacroObstacle a R G) := by
  intro r R h x hx
  exact ds_conn_mono (union_subset_union (ds_boxRegion_mono a h) Subset.rfl) hx

theorem ds_macro_obstacle_in_box {d : ℕ} (a : Lattice d) (R M : ℕ)
    (G : Set (Lattice d)) (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M) :
    dsMacroObstacle a R G ⊆ dsBoxRegion a (R+M+1) := by
  intro x hx
  have ha : a ∈ dsBoxRegion a R := by intro i; omega
  obtain ⟨y,hy,hxy⟩ := ds_union_component_near_base _ _ _ hG ha hx
  have hp := ds_boxRegion_near hy hxy
  simpa only [Nat.add_assoc] using hp

def dsDynamicRedBudget (d R M : ℕ) : ℕ :=
  2*(3*(4*(R+1)*(d+1)+2*(d*(M+1)))+2*(M+1))

/-- Invoke the already verified blue and red metric comparison and the
actual first-seed race in one merged macro component. Only explicit set
inclusions and radii/clock inequalities are inputs. -/
theorem ds_actual_macro_local_capture {d : ℕ} {I : Type*} {κ : ℝ} (hd : 2 ≤ d)
    (a : Lattice d) (small large M0 l : ℕ)
    {S F M O G : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M) (hDO : ∀ i, D i ⊆ O)
    (hOG : O ⊆ G) (hS : S ∩ M ⊆ ⋃ i,C i)
    (hF : F ∩ M ⊆ dsBoxRegion a small) (hRadius : small ≤ large)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hOld : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M0)
    (hm : DSStageMetric O G 2)
    (hBox : dsBoxRegion a (large+M0+2+7*(M0+1)) ⊆ M)
    (hfar : d*(small+M0+2)+(M0+1)+2*l+7*(M0+1) ≤ large+1)
    (hstrict : 0 < l)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ (S∪F) M h T)
    (hfast : (dsDynamicRedBudget d large M0:ℝ)*h.r < (l:ℝ)*h.ξ) :
    dsBlueAt h T ∩ M ⊆ dsMacroObstacle a large G ∪ ⋃ i,C i := by
  let B := dsMacroObstacle a large G
  let U := dsMacroObstacle a small G
  let K := 7*(M0+1)
  let H := dsMacroGate a large G
  let W := Oᶜ ∩ {z ∈ dsBoxRegion a (large+M0+2+K) |
    ∃ i, a i + (large+1:ℕ) ≤ z i + K ∨ z i ≤ a i - (large+1:ℕ) + K}
  have hGate : H ⊆ W := by
    intro z hz
    obtain ⟨hzG,hzB,i,hi⟩ := ds_macroGate_band a large G M0 hG hz
    refine ⟨fun h => hzG (hOG h),ds_boxRegion_mono _ (Nat.le_add_right _ _) hzB,i,?_⟩
    dsimp [K]
    rcases hi with hi | hi <;> omega
  have hWM : W ⊆ M := fun _ h => hBox h.2.1
  have hWC : Disjoint W (⋃ i,C i) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
    exact hy.1 (hDO i (hCD i hi))
  have hIn : Disjoint (dsInnerBoundary M) B := by
    apply disjoint_left.mpr
    rintro x ⟨_,y,hy,he⟩ hxB
    have hxBox := ds_macro_obstacle_in_box _ _ _ _ hG hxB
    have hyBox := ds_box_exit _ _ hxBox (ds_adjacent_symm he)
    exact hy (hBox (ds_boxRegion_mono a (by omega) hyBox))
  have hFsmall : F ∩ M ⊆ U := hF.trans (ds_box_subset_macro_obstacle _ _ _)
  have hFB : F ∩ M ⊆ B := hFsmall.trans (ds_macro_obstacle_mono a G hRadius)
  have hHit (i) (h : ∃ x ∈ D i, x ∈ F) : D i ⊆ U := by
    obtain ⟨x,hx,hxF⟩ := h
    intro y hy
    exact ds_conn_trans (hFsmall ⟨hxF,hDM i hx⟩)
      (ds_conn_mono (fun _ h => Or.inr (hOG (hDO i h))) (hconn i x hx y hy))
  have hold (x) (hx : x ∉ G) (y) (hy : y ∉ G) : ∃ n ≤ 2*dsL1 x y, DSRedWalk Oᶜ x n y := by
    obtain ⟨n,hn,hle⟩ := (hm x hx y hy).1
    exact ⟨n,by exact_mod_cast hle,hn⟩
  have hWalk (x) (hx : x ∈ H) (y) (hy : y ∈ H) :
      ∃ n ≤ dsDynamicRedBudget d large M0, DSRedWalk W x n y := by
    have he : (M0+1)+2*(3*(M0+1)) = K := by dsimp [K]; omega
    simpa only [dsDynamicRedBudget,W,he] using
      ds_macroGate_red_detours hd a large M0 2 O G hG hold hx hy
  have hPaid (x) (hx : x ∈ U ∩ M) (y) (hy : y ∈ W) (n)
      (hp : DSCostWalk (⋃ i,D i) x n y) : l ≤ n := by
    obtain ⟨i,hi⟩ := hy.2.2
    have hcoord := ds_l1_coordinate a y i
    have hlow : d*(small+M0+2)+(M0+1)+2*l ≤ dsL1 a y := by
      dsimp [K] at hi
      rcases hi with hi | hi <;> omega
    have hyU : y ∉ U := by
      intro hy
      have hBox := ds_macro_obstacle_in_box _ _ _ _ hG hy
      have hn : dsL1 a y ≤ d*(small+M0+1) := ds_boxRegion_l1_le hBox
      have hmul : d*(small+M0+1) ≤ d*(small+M0+2) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact ds_small_macro_gate_cost a small M0 l O G D hDO hG hm hx.1 hyU hlow hp
  have hSafe : Disjoint H (dsBlueAt h T) :=
    ds_first_fresh_race_gate_safe C D hCD hDM hS (fun _ h => ⟨hFsmall h,hFB h⟩)
      hnb hsep hconn hOld hHit hWM hGate hWC hIn ha _ l hWalk hPaid hfast
  exact ds_macro_race_final_capture a large C D hCD hDM (fun i => (hDO i).trans hOG)
    hconn hS hFB hnb hsep hOld ha hSafe

#print axioms ds_actual_macro_local_capture
end SIR
