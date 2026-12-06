import DSConcreteGuardComponents
import DSBallPairRepair

noncomputable section
open Classical Set
namespace SIR

/-- Metric repair for one later-scale excursion, once the small macro
obstacle has been identified inside its large guard component. Both
directions pay for the detour using an actual unchanged prefix. -/
theorem ds_successor_local_pair {d : ℕ}
    (O O' G B V : Set (Lattice d)) (x y : Lattice d) (delta L : ℕ)
    (hx : x ∉ B) (hy : y ∉ B) (hxG : x ∉ G)
    (hOld : DSStageMetric O G 2)
    (hRedSafe : (V \ B) ∩ Oᶜ ⊆ O'ᶜ)
    (hSame : ∀ v ∈ V \ B, v ∈ O' ↔ v ∈ O)
    (hPort : ∀ p ∈ V, DSExteriorPortal ExternalAdjacent B p →
      p ∉ G ∧ 2*delta ≤ dsL1 x p)
    (hRed : ∀ a b, DSExteriorPortal ExternalAdjacent B a → DSExteriorPortal ExternalAdjacent B b →
      ∃ n ≤ L, DSRedWalk O'ᶜ a n b)
    (hBlue : ∀ a b, DSExteriorPortal ExternalAdjacent B a → DSExteriorPortal ExternalAdjacent B b →
      dsL1 a b ≤ L) :
    (∀ n, DSGraphRoute ExternalAdjacent (V ∩ Oᶜ) (fun _ _ => 1) x n y →
      ∃ m, DSGraphRoute ExternalAdjacent O'ᶜ (fun _ _ => 1) x m y ∧ delta*m ≤ (delta+L)*n) ∧
    (∀ n, DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost O') x n y →
      ∃ m, DSGraphRoute ExternalAdjacent univ (dsOuterEdgeCost O) x m y ∧ delta*m ≤ (delta+L)*n) := by
  have hWeights (a : Lattice d) (ha : a ∈ V \ B) (b : Lattice d) (hb : b ∈ V \ B)
      (_ : ExternalAdjacent a b) : dsOuterEdgeCost O' a b = dsOuterEdgeCost O a b := by
    simp [dsOuterEdgeCost,hSame a ha,hSame b hb]
  constructor
  · intro n hp
    apply ds_graphRoute_repair_buffered ExternalAdjacent (V ∩ Oᶜ) O'ᶜ B
      (fun _ _ => 1) (fun _ _ => 1) L delta
      (fun _ h => hRedSafe ⟨⟨h.1.1,h.2⟩,h.1.2⟩) (by simp)
      (fun a _ b _ ha hb => by
        obtain ⟨m,hm,hw⟩ := hRed a b ha hb
        exact ⟨m,hm,ds_graphRoute_of_redWalk hw⟩)
      hx hy ?_ hp
    intro p k hp hwalk
    have hdist := ds_graphRoute_unit_l1 hwalk
    have hpV := (ds_graphRoute_end hwalk).1.1
    have hlow := (hPort p hpV hp).2
    omega
  · intro n hp
    apply ds_graphRoute_repair_buffered ExternalAdjacent V univ B
      (dsOuterEdgeCost O') (dsOuterEdgeCost O) L delta (subset_univ _)
      (fun a ha b hb he => (hWeights a ha b hb he).ge)
      (fun a _ b _ ha hb => by
        obtain ⟨m,hm,hw⟩ := ds_costWalk_of_redWalk (D := O) (ds_rectangular_walk a b)
        exact ⟨m,hm.trans (hBlue a b ha hb),ds_graphRoute_of_costWalk hw⟩)
      hx hy ?_ hp
    intro p k hp hwalk
    obtain ⟨hpG,hlow⟩ := hPort p (ds_graphRoute_end hwalk).1 hp
    have hcost := ds_costWalk_of_graphRoute (ds_graphRoute_eq_weights hWeights hwalk)
    have hbound := (hOld x hxG p hpG).2 k hcost
    have hbound' : dsL1 x p ≤ 2*k := by exact_mod_cast hbound
    omega

#print axioms ds_successor_local_pair
end SIR
