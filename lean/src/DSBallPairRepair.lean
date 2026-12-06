import DSBallPortalGeometry

noncomputable section
open Classical Set
namespace SIR

theorem ds_graphRoute_eq_weights {α : Type*} {e : α → α → Prop}
    {V : Set α} {w v : α → α → ℕ}
    (heq : ∀ x ∈ V, ∀ y ∈ V, e x y → w x y = v x y)
    {x y : α} {n : ℕ} (p : DSGraphRoute e V w x n y) :
    DSGraphRoute e V v x n y := by
  induction p with
  | refl h => exact .refl h
  | step p he hz ih =>
    rw [heq _ (ds_graphRoute_end p) _ hz he]
    exact .step ih he hz

theorem ds_graphRoute_unit_l1 {d : ℕ} {V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSGraphRoute ExternalAdjacent V (fun _ _ => 1) x n y) :
    dsL1 x y ≤ n := ds_redWalk_l1_le (ds_redWalk_of_graphRoute p)

theorem ds_ball_far_exterior_portal {d : ℕ} (a : Lattice d) (r g : ℕ) {x b : Lattice d}
    (hx : x ∉ dsBall g a) (hb : DSExteriorPortal ExternalAdjacent (dsBall r a) b) :
    g-r ≤ dsL1 x b := by
  have hp := ds_ball_portal_exact a r hb
  have hh := ds_l1_triangle a b x
  rw [ds_l1_comm b x] at hh
  change ¬ dsL1 a x ≤ g at hx
  omega

/-- Local quantitative first-layer comparison. The true excursion is
confined to a guard ball and its two doors, so other seeds contribute no
zero cost and cannot interfere with the detour. -/
theorem ds_ball_pair_repair {d : ℕ} (hd : 2 ≤ d)
    (a : Lattice d) (r g : ℕ) (O V : Set (Lattice d))
    (hVO : V \ dsBall r a ⊆ Oᶜ)
    (hSafe : (dsBall r a)ᶜ ∩ dsBoxRegion a (r+1) ⊆ Oᶜ)
    {x y : Lattice d} (hx : x ∉ dsBall g a) (hy : y ∉ dsBall g a) (hrg : r ≤ g) :
    let den := g-r
    let num := den+4*(r+1)*(d+2)
    (∀ n, DSGraphRoute ExternalAdjacent V (fun _ _ => 1) x n y →
      ∃ m, DSGraphRoute ExternalAdjacent Oᶜ (fun _ _ => 1) x m y ∧ den*m ≤ num*n) ∧
    (∀ n, DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost O) x n y →
      ∃ m, DSGraphRoute ExternalAdjacent univ (fun _ _ => 1) x m y ∧ den*m ≤ num*n) := by
  dsimp only
  have hx' : x ∉ dsBall r a := fun h => hx (h.trans hrg)
  have hy' : y ∉ dsBall r a := fun h => hy (h.trans hrg)
  have heq (v : Lattice d) (hv : v ∈ V \ dsBall r a) (w : Lattice d)
      (hw : w ∈ V \ dsBall r a) (_ : ExternalAdjacent v w) :
      dsOuterEdgeCost O v w = (1:ℕ) := by
    have hv' : v ∉ O := hVO hv
    have hw' : w ∉ O := hVO hw
    simp [dsOuterEdgeCost,hv',hw']
  constructor
  · intro n hp
    exact ds_graphRoute_repair_buffered ExternalAdjacent V Oᶜ (dsBall r a)
      (fun _ _ => 1) (fun _ _ => 1) (4*(r+1)*(d+2)) (g-r)
      hVO (by simp) (fun v _ w _ hV hW => by
        obtain ⟨m,hm,hw⟩ := ds_ball_portal_detour hd a r hV hW
        exact ⟨m,hm,ds_graphRoute_of_redWalk (ds_redWalk_mono hSafe hw)⟩)
      hx' hy' (fun b l hb hp => (ds_ball_far_exterior_portal a r g hx hb).trans
        (ds_graphRoute_unit_l1 hp)) hp
  · intro n hp
    exact ds_graphRoute_repair_buffered ExternalAdjacent V univ (dsBall r a)
      (dsOuterEdgeCost O) (fun _ _ => 1) (4*(r+1)*(d+2)) (g-r)
      (subset_univ _) (fun v hv w hw he => (heq v hv w hw he).ge)
      (fun v _ w _ hV hW => by
        have h1 := ds_ball_portal_exact a r hV
        have h2 := ds_ball_portal_exact a r hW
        have h3 := ds_l1_triangle v a w
        rw [ds_l1_comm v a] at h3
        have h4 : dsL1 v w ≤ 2*(r+1) := by omega
        have h5 : 2*(r+1) ≤ 4*(r+1)*(d+2) := by nlinarith
        exact ⟨_,h4.trans h5,ds_graphRoute_of_redWalk (ds_redWalk_mono (subset_univ _)
          (ds_rectangular_walk v w))⟩)
      hx' hy' (fun b l hb hp => (ds_ball_far_exterior_portal a r g hx hb).trans
        (ds_graphRoute_unit_l1 (ds_graphRoute_eq_weights heq hp))) hp

#print axioms ds_ball_pair_repair
end SIR
