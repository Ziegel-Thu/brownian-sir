import DSMacroObstacleRepair

noncomputable section
open Classical Set
namespace SIR

theorem ds_box_from_center_connected {d : ℕ} (a : Lattice d) (R : ℕ) {x : Lattice d}
    (hx : x ∈ dsBoxRegion a R) : ExternalConnectedIn (dsBoxRegion a R) a x := by
  apply ds_conn_mono ?_ (ds_redWalk_connected (ds_rectangular_walk a x))
  intro z hz i
  have h := hz i
  have hh := hx i
  omega

theorem ds_box_subset_macro_obstacle {d : ℕ} (a : Lattice d) (R : ℕ) (G : Set (Lattice d)) :
    dsBoxRegion a R ⊆ dsMacroObstacle a R G := by
  intro x hx
  exact ds_conn_mono subset_union_left (ds_box_from_center_connected a R hx)

theorem ds_macroObstacle_subset_guard {d : ℕ} (a : Lattice d) (R : ℕ) (G G' : Set (Lattice d))
    (hG : G ⊆ G') (hBox : dsBoxRegion a R ⊆ G') :
    dsMacroObstacle a R G ⊆ G' := by
  intro x hx
  change ExternalConnectedIn (dsBoxRegion a R ∪ G) a x at hx
  have h : x ∈ dsBoxRegion a R ∪ G := by cases hx <;> assumption
  exact h.elim (fun h => hBox h) (fun h => hG h)

def dsMacroRepairBudget (d P M : ℕ) : ℕ :=
  2*(3*(4*(P+7*(M+1)+1)*(d+1)+2*(d*(M+1)))+2*(M+1)) +
    2*(d*(P+7*(M+1)+M+2))

/-- Actual local portal comparison around one fresh center, assuming only
the explicitly isolated changed region and its distance to the doors.
Neither path inequality is taken as a hypothesis. -/
theorem ds_macro_successor_local_pair {d : ℕ} (hd : 2 ≤ d)
    (a : Lattice d) (P M delta : ℕ) (O O' G G' V : Set (Lattice d))
    (hO : O ⊆ O') (hGsub : G ⊆ G')
    (hBoxG : dsBoxRegion a (P+7*(M+1)) ⊆ G')
    (hG : ∀ u v, ExternalConnectedIn G u v → dsL1 u v ≤ M)
    (hOld : DSStageMetric O G 2)
    (hNew : ∀ z, z ∈ dsBoxRegion a (P+14*(M+1)+M+2) → z ∈ O' → z ∉ O →
      z ∈ dsBoxRegion a P)
    (hLocal : ∀ z ∈ V, z ∈ O' → z ∉ O → z ∈ dsBoxRegion a P)
    {x y : Lattice d} (hx : x ∉ G') (hy : y ∉ G')
    (hBuffer : 2*delta+d*(P+7*(M+1)+M+2) ≤ dsL1 a x) :
    (∀ n, DSGraphRoute ExternalAdjacent (V ∩ Oᶜ) (fun _ _ => 1) x n y →
      ∃ m, DSGraphRoute ExternalAdjacent O'ᶜ (fun _ _ => 1) x m y ∧
        delta*m ≤ (delta+dsMacroRepairBudget d P M)*n) ∧
    (∀ n, DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost O') x n y →
      ∃ m, DSGraphRoute ExternalAdjacent univ (dsOuterEdgeCost O) x m y ∧
        delta*m ≤ (delta+dsMacroRepairBudget d P M)*n) := by
  let R := P+7*(M+1)
  let B := dsMacroObstacle a R G
  have hsub : B ⊆ G' := ds_macroObstacle_subset_guard a R G G' hGsub hBoxG
  have hIn : dsBoxRegion a P ⊆ B := (ds_boxRegion_mono a (by dsimp [R]; omega)).trans
    (ds_box_subset_macro_obstacle a R G)
  have hs (z : Lattice d) (hz : z ∈ V \ B) : z ∈ O' ↔ z ∈ O := by
    refine ⟨?_,fun h => hO h⟩
    intro hoc
    by_contra hno
    exact hz.2 (hIn (hLocal z hz.1 hoc hno))
  apply ds_successor_local_pair O O' G B V x y delta (dsMacroRepairBudget d P M)
    (fun h => hx (hsub h)) (fun h => hy (hsub h)) (fun h => hx (hGsub h)) hOld
    (fun z hz hn => hz.2 ((hs z hz.1).mp hn)) hs
  · intro p _ hp
    obtain ⟨hpG,hpa⟩ := ds_macro_obstacle_portal_bound a R M G hG hp
    have hh := ds_l1_triangle a p x
    rw [ds_l1_comm p x] at hh
    exact ⟨hpG,by dsimp [R] at hpa; omega⟩
  · intro u v hu hv
    obtain ⟨n,hn,hp⟩ := ds_macro_obstacle_red_repair hd a P M O O' G hG hOld hNew hu hv
    exact ⟨n,hn.trans (Nat.le_add_right _ _),hp⟩
  · intro u v hu hv
    have hu' := (ds_macro_obstacle_portal_bound a R M G hG hu).2
    have hv' := (ds_macro_obstacle_portal_bound a R M G hG hv).2
    have htri := ds_l1_triangle u a v
    rw [ds_l1_comm u a] at htri
    have hh : dsL1 u v ≤ 2*(d*(P+7*(M+1)+M+2)) := by dsimp [R] at hu' hv'; omega
    exact hh.trans (Nat.le_add_left _ _)

#print axioms ds_macro_successor_local_pair
end SIR
