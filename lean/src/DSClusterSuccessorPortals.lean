import DSExcursionGuardRoute

noncomputable section
open Classical Set
namespace SIR

theorem ds_boxRegion_l1_le {d : ℕ} {a x : Lattice d} {r : ℕ}
    (h : x ∈ dsBoxRegion a r) : dsL1 a x ≤ d*r := by
  rw [ds_boxRegion_eq] at h
  exact ds_l1_le_of_in_box h

/-- The geometric two-sided portal condition for a new separated cluster
layer. The two path bounds are conclusions, not inputs. The remaining
hypotheses here are only actual set containment, component sizes, spacing,
and the old metric. -/
theorem ds_cluster_successor_portals {d : ℕ} {I : Type*} (hd : 2 ≤ d)
    (O O' G G' : Set (Lattice d)) (a : I → Lattice d) (P R M delta Q g : ℕ)
    (hO : O ⊆ O') (hO' : O' ⊆ G') (hGsub : G ⊆ G')
    (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M)
    (hOld : DSStageMetric O G 2)
    (hCover : O' ⊆ O ∪ ⋃ i, dsBoxRegion (a i) P)
    (hP : P ≤ R)
    (hUnique : ∀ i j x y, x ∈ dsBoxRegion (a i) R → y ∈ dsBoxRegion (a j) R →
      ExternalConnectedIn G' x y → i=j)
    (hSep : ∀ i j, i ≠ j → Q < dsL1 (a i) (a j))
    (hIso : d*(P+14*(M+1)+M+2)+d*P ≤ Q)
    (hGuard : ∀ i, dsBall g (a i) ⊆ G')
    (hBuffer : 2*delta+d*(P+7*(M+1)+M+2) ≤ g) :
    DSPortalPair O O' G' (delta+dsMacroRepairBudget d P M) delta := by
  have hrepair (x y z : Lattice d) (hx : x ∉ G') (hy : y ∉ G') :
      let V := insert y (insert x (dsNNComp G' z))
      (∀ n, DSGraphRoute ExternalAdjacent (V ∩ Oᶜ) (fun _ _ => 1) x n y →
        ∃ m, DSGraphRoute ExternalAdjacent O'ᶜ (fun _ _ => 1) x m y ∧
          delta*m ≤ (delta+dsMacroRepairBudget d P M)*n) ∧
      (∀ n, DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost O') x n y →
        ∃ m, DSGraphRoute ExternalAdjacent univ (dsOuterEdgeCost O) x m y ∧
          delta*m ≤ (delta+dsMacroRepairBudget d P M)*n) := by
    let V := insert y (insert x (dsNNComp G' z))
    change (∀ n, DSGraphRoute ExternalAdjacent (V ∩ Oᶜ) (fun _ _ => 1) x n y → _) ∧
      (∀ n, DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost O') x n y → _)
    have hV (w : Lattice d) (hw : w ∈ V) (hwO : w ∈ O') :
        w ∈ dsNNComp G' z := by
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact (hy (hO' hwO)).elim
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact (hx (hO' hwO)).elim
      · exact hw
    by_cases hFound : ∃ i w, w ∈ dsNNComp G' z ∧ w ∈ dsBoxRegion (a i) R
    · obtain ⟨i,w,hw,hwi⟩ := hFound
      have hLocal : ∀ v ∈ V, v ∈ O' → v ∉ O → v ∈ dsBoxRegion (a i) P := by
        intro v hv hv' hno
        have hvC := hV v hv hv'
        have hh := (hCover hv').resolve_left hno
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        have hji := hUnique i j w v hwi (ds_boxRegion_mono _ hP hj) (ds_nnComp_connected hw hvC)
        rwa [← hji] at hj
      have hNew : ∀ v ∈ dsBoxRegion (a i) (P+14*(M+1)+M+2), v ∈ O' → v ∉ O →
          v ∈ dsBoxRegion (a i) P := by
        intro v hv hv' hnot
        obtain ⟨j,hj⟩ := mem_iUnion.mp ((hCover hv').resolve_left hnot)
        by_cases hij : i = j
        · simpa [hij] using hj
        · have h1 : dsL1 (a i) v ≤ d*(P+14*(M+1)+M+2) :=
            ds_boxRegion_l1_le hv
          have h2 : dsL1 (a j) v ≤ d*P := ds_boxRegion_l1_le hj
          have h3 := ds_l1_triangle (a i) v (a j)
          rw [ds_l1_comm v (a j)] at h3
          have h4 := hSep i j hij
          omega
      have hBox : dsBoxRegion (a i) (P+7*(M+1)) ⊆ G' := by
        intro v h
        apply hGuard i
        have hdv : dsL1 (a i) v ≤ d*(P+7*(M+1)) :=
          ds_boxRegion_l1_le h
        have hh : d*(P+7*(M+1)) ≤ d*(P+7*(M+1)+M+2) :=
          Nat.mul_le_mul_left _ (by omega)
        exact hdv.trans (hh.trans (by omega))
      have hFar : g < dsL1 (a i) x := by
        by_contra! hn
        exact hx (hGuard i hn)
      exact ds_macro_successor_local_pair hd (a i) P M delta O O' G G' V
        hO hGsub hBox hG hOld hNew hLocal hx hy (by omega)
    · have hEq (v : Lattice d) (hv : v ∈ V) : v ∈ O' ↔ v ∈ O := by
        refine ⟨?_,fun h => hO h⟩
        intro hv'
        by_contra hn
        obtain ⟨i,hi⟩ := mem_iUnion.mp ((hCover hv').resolve_left hn)
        exact hFound ⟨i,v,hV v hv hv',ds_boxRegion_mono _ hP hi⟩
      have hNum : delta ≤ delta+dsMacroRepairBudget d P M := by omega
      constructor
      · intro n p
        exact ⟨n,ds_graphRoute_mono_region (fun v hv hp => hv.2 ((hEq v hv.1).mp hp)) p,
          Nat.mul_le_mul_right n hNum⟩
      · intro n p
        have p' := ds_graphRoute_eq_weights (v := dsOuterEdgeCost O) (fun u hu v hv _ =>
          by simp [dsOuterEdgeCost,hEq u hu,hEq v hv]) p
        exact ⟨n,ds_graphRoute_mono_region (subset_univ _) p',Nat.mul_le_mul_right n hNum⟩
  constructor
  · intro x b y k hp he hyO hy
    have hx : x ∉ G' := (ds_open_excursion_start hp).2
    rcases ds_guard_route_decompose hp he hyO with ⟨rfl,rfl⟩ | ⟨z,_,hr⟩
    · exact ⟨1,.step (.refl (fun h => hx (hO' h))) he (fun h => hy (hO' h)),by simp⟩
    · have hsub : Oᶜ ∩ insert y (insert x (dsNNComp G' z)) ⊆
          insert y (insert x (dsNNComp G' z)) ∩ Oᶜ := fun _ h => ⟨h.2,h.1⟩
      exact (hrepair x y z hx hy).1 _ (ds_graphRoute_mono_region hsub hr)
  · intro x b y k hp he hy
    have hx : x ∉ G' := (ds_open_excursion_start hp).2
    rcases ds_guard_route_decompose hp he (mem_univ y) with ⟨rfl,rfl⟩ | ⟨z,_,hr⟩
    · have hxO : x ∉ O' := fun h => hx (hO' h)
      have hyO : y ∉ O' := fun h => hy (hO' h)
      have hEdge : dsOuterEdgeCost O x y = dsOuterEdgeCost O' x y := by
        have hxOld : x ∉ O := fun h => hxO (hO h)
        have hyOld : y ∉ O := fun h => hyO (hO h)
        simp [dsOuterEdgeCost,hxO,hyO,hxOld,hyOld]
      exact ⟨0+dsOuterEdgeCost O x y,.step (.refl (mem_univ x)) he (mem_univ y),by
        rw [hEdge]; exact Nat.mul_le_mul_right _ (by omega)⟩
    · exact (hrepair x y z hx hy).2 _ (ds_graphRoute_mono_region (fun _ h => h.2) hr)

#print axioms ds_cluster_successor_portals
end SIR
