import DSCaptureScales

noncomputable section
open Classical Set
namespace SIR

theorem ds_metricPrefix_into_full {d : ℕ} (Q : ℕ) (b : ℕ → ℕ) (s : SeedField d) (n : ℕ) :
    dsMetricPrefix Q b s n ⊆
      dsFill (dsEngulf (dsLatticeAnnuli (dsQuadraticScales Q)) (fun k x => dsBall (b k) x)
        (seedSet s)) := by
  apply ds_fill_mono
  rintro x ⟨k,_,a,ha,hx⟩
  exact ⟨k,a,ha,hx⟩

/-- The exact certified successor at every actual annular scale.
Radii, full component domains, and the seed assignments are now explicit. -/
theorem ds_final_annular_certified_step {d : ℕ} (hd : 2 ≤ d) (Q : ℕ)
    (hQ : 24 ≤ Q) (hQd : 8*d ≤ Q) (hFloor : dsCaptureFloor d ≤ Q)
    (g : ℕ → ℕ) (hg : Monotone g)
    (hcg : ∀ n, dsMetricGrowRadius Q (dsCaptureOuterFactor d) n ≤ g n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (hMetric : ∀ s : SeedField d, DSAllCarved (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) →
      ∀ n, DSStageMetric (dsMetricPrefix Q (dsMetricGrowRadius Q (dsCaptureOuterFactor d)) s n)
        (dsMetricPrefix Q g s n) 2) :
    DSCertifiedSuccessorLeaf
      (dsAnnularBlueprint d Q (dsMetricGrowRadius Q (dsCaptureInnerFactor d)) g
        (ds_growth_radius_mono Q _ (by omega)) hg (dsCaptureKappa d) (ds_capture_kappa_gt_one d))
      Q (dsMetricGrowRadius Q (dsCaptureInnerFactor d)) (dsMetricGrowRadius Q (dsCaptureOuterFactor d)) := by
  let b := dsMetricGrowRadius Q (dsCaptureInnerFactor d)
  let c := dsMetricGrowRadius Q (dsCaptureOuterFactor d)
  let P := dsAnnularBlueprint d Q b g
    (ds_growth_radius_mono Q _ (by omega)) hg (dsCaptureKappa d) (ds_capture_kappa_gt_one d)
  change DSCertifiedSuccessorLeaf P Q b c
  intro s hs k F
  let n := k+1
  let u := dsQuadraticScales Q
  let v := dsPreviousScale Q n
  let small := 4*v
  let large := dsCaptureL d*v
  let M0 := 2*(d*v)
  let outer := large+8*M0+10
  let G := dsMetricPrefix Q g s n
  let O := dsMetricPrefix Q c s n
  let S := dsSeedsThrough P.annulus (seedSet s) k
  let L := dsLayer P.annulus (seedSet s) n
  let A := 2*dsRadiusBudget u n
  let J := dsClusterCells L A
  let X (j : J) := dsBoxRegion (dsClusterCenter j) outer
  let B (j : J) := dsMacroObstacle (dsClusterCenter j) large G
  let D := F.patches.outer
  let V := (⋃ i,D i) ∪ ⋃ j,X j
  have hv : 1 ≤ v := by
    change 1 ≤ Q^((k+1)^2)
    exact one_le_pow₀ (by omega)
  obtain ⟨hSmall,hCorr,hShell,hBsize,hXsize,hFar,hRed⟩ := ds_macro_numeric_bounds (d:=d) hd hv
  change small ≤ large at hSmall
  change large+M0+2+7*(M0+1) ≤ outer at hCorr
  change large+M0+1+1 ≤ outer at hShell
  change d*(large+M0+1) ≤ b n at hBsize
  change d*outer ≤ dsCaptureOuterFactor d*v at hXsize
  change d*(small+M0+2)+(M0+1)+2*v+7*(M0+1) ≤ large+1 at hFar
  change dsDynamicRedBudget d large M0 ≤ dsCaptureRedFactor d*v at hRed
  have hOG : O ⊆ G := ds_metricPrefix_mono_radius Q hcg s n
  have hG (x y) (h : ExternalConnectedIn G x y) : dsL1 x y ≤ M0 :=
    ds_concrete_filled_diameter hd Q hQ hQd g hg8 (seedSet s) n h
  have hD (i) : D i ⊆ G := (F.outer_prefix i).trans hOG
  have hOldPaths (x y) (h : DSPathIn ExternalAdjacent (⋃ i,D i) x y) : dsL1 x y ≤ M0 := by
    have hTo (x y) (h : DSPathIn ExternalAdjacent (⋃ i,D i) x y) : ExternalConnectedIn G x y := by
      induction h with
      | refl hx => exact .refl x (iUnion_subset hD hx)
      | step _ he hy ih => exact .step ih he (iUnion_subset hD hy)
    exact hG x y (hTo x y h)
  have hCenters := ds_annular_center_geometry Q hQ s n
  have hFresh (x) (hx : x ∈ L) : ∃ j : J, x ∈ dsBoxRegion (dsClusterCenter j) small := by
    obtain ⟨j,hj⟩ := hCenters.2 x hx
    refine ⟨j,?_⟩
    rw [ds_boxRegion_eq]
    exact ds_l1_mem_box _ _ _ hj
  have hXconn (j) (x) (hx : x ∈ X j) (y) (hy : y ∈ X j) : ExternalConnectedIn (X j) x y :=
    ds_conn_trans (ds_conn_reverse (ds_box_from_center_connected _ _ hx))
      (ds_box_from_center_connected _ _ hy)
  have hBbox (j) : B j ⊆ dsBoxRegion (dsClusterCenter j) (large+M0+1) :=
    ds_macro_obstacle_in_box _ _ _ _ hG
  have hBX (j) : B j ⊆ X j :=
    (hBbox j).trans (ds_boxRegion_mono _ ((Nat.le_succ _).trans hShell))
  have hBnb (j) (x y) (hx : x ∈ B j) (he : ExternalAdjacent x y) : y ∈ X j :=
    ds_boxRegion_mono _ hShell (ds_box_exit _ _ (hBbox j hx) he)
  have hBpref (j) : B j ⊆ dsMetricPrefix Q b s (n+1) := by
    intro x hx
    have hnear := ds_boxRegion_l1_le (hBbox j hx)
    rw [ds_metricPrefix_succ_raw_cloud]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨dsClusterCenter j,ds_cluster_center_mem j,hnear.trans hBsize⟩))
  have hXpref (j) : X j ⊆ dsMetricPrefix Q c s (n+1) := by
    intro x hx
    have hnear := ds_boxRegion_l1_le hx
    have hcv : dsCaptureOuterFactor d*v ≤ c n :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    rw [ds_metricPrefix_succ_raw_cloud]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨dsClusterCenter j,ds_cluster_center_mem j,hnear.trans (hXsize.trans hcv)⟩))
  have hXsep (i j : J) (hne : i ≠ j) (x) (hx : x ∈ X i) (y) (hy : y ∈ X j) :
      M0+2 < dsL1 x y := by
    have h1 := ds_l1_triangle (dsClusterCenter i) x (dsClusterCenter j)
    have h2 := ds_l1_triangle x y (dsClusterCenter j)
    rw [ds_l1_comm y (dsClusterCenter j)] at h2
    have hx' := (ds_boxRegion_l1_le hx).trans hXsize
    have hy' := (ds_boxRegion_l1_le hy).trans hXsize
    have hh : u n < dsL1 (dsClusterCenter i) (dsClusterCenter j) := hCenters.1 i j hne
    have hQv := (Nat.mul_le_mul_right v hFloor).trans (ds_quadscales_ratio Q (by omega) n)
    change dsCaptureFloor d*v ≤ u n at hQv
    have he : dsCaptureFloor d*v = 2*(dsCaptureOuterFactor d*v)+M0+2*v := by
      unfold dsCaptureFloor
      dsimp [M0]
      ring
    rw [he] at hQv
    omega
  have hFreshCover : dsLayer P.annulus (seedSet s) (k+1) ⊆ ⋃ j,B j := by
    intro x hx
    obtain ⟨j,hj⟩ := hFresh x hx
    exact mem_iUnion.mpr ⟨j,ds_box_subset_macro_obstacle _ _ _ (ds_boxRegion_mono _ hSmall hj)⟩
  apply ds_certified_successor_builder F X B hXconn hBX hBnb
    hFreshCover hBpref (fun j => (hBpref j).trans (ds_metricPrefix_into_full Q b s _))
    hXpref (fun j => (hXpref j).trans ((ds_metricPrefix_mono_radius Q hcg s _).trans
      (ds_metricPrefix_into_full Q g s _))) ?_
  · dsimp only
    intro j z hz h T ha
    let E := dsNNComp V z
    obtain ⟨x,hxX,hxE⟩ := hz
    have hXsub (i) : X i ⊆ V := fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)
    have hXE : X j ⊆ E := ds_nnComp_transports_subset (hXsub j) (hXconn j) hxX hxE
    let I := {i // D i ⊆ E}
    have hDi (i) : D i ⊆ V := fun _ h => Or.inl (mem_iUnion.mpr ⟨i,h⟩)
    have hS (x) (hx : x ∈ S ∩ E) : x ∈ ⋃ i : I,F.patches.inner i.val := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (F.patches.seeds_covered hx.1)
      have hD' := F.patches.inner_subset_outer i hi
      have hI : D i ⊆ E := ds_nnComp_transports_subset (hDi i) (F.outer_connected i) hD' hx.2
      exact mem_iUnion.mpr ⟨⟨i,hI⟩,hi⟩
    have hL (y) (hy : y ∈ L ∩ E) : y ∈ dsBoxRegion (dsClusterCenter j) small := by
      obtain ⟨i,hi⟩ := hFresh y hy.1
      have hiX : y ∈ X i := hBX i (ds_box_subset_macro_obstacle _ _ _ (ds_boxRegion_mono _ hSmall hi))
      have hj := ds_merged_component_at_most_one_new D X M0 hOldPaths hXsep hxE hxX hy.2 hiX
      simpa [← hj] using hi
    rw [ds_seedsThrough_succ] at ha
    have ha0 : DSRestrictedSSP P.kappa ((S∪L)∩E) E h T := ha
    have ha' : DSRestrictedSSP P.kappa (S∪L) E h T :=
      ds_restricted_seed_congr ha0 (fun _ hy _ _ _ => ⟨fun h => h.1,fun h => ⟨h,hy⟩⟩)
    exact ds_actual_macro_local_capture hd (dsClusterCenter j) small large M0 v
      (fun i : I => F.patches.inner i.val) (fun i : I => D i.val)
      (fun i => F.patches.inner_subset_outer i.val) (fun i => i.property)
      (fun i => F.outer_prefix i.val) hOG hS hL hSmall
      (fun i => F.patches.shell i.val)
      (fun i j hne => F.patches.separated i.val j.val (fun h => hne (Subtype.ext h)))
      (fun i => F.outer_connected i.val) (fun i => F.patches.local_capture i.val)
      hG (hMetric s hs n) ((ds_boxRegion_mono _ hCorr).trans hXE) hFar (by omega)
      ha' (ds_clock_from_red_factor (by omega) hRed ha'.red_clock_pos ha'.ratio)

#print axioms ds_final_annular_certified_step
end SIR
