import DSDetourFirstContact

noncomputable section
open Classical Set
namespace SIR

/-- The upper red and lower blue metrics at the same finite scale. -/
def DSStageMetric {d : ℕ} (O G : Set (Lattice d)) (K : ℝ) : Prop :=
  ∀ x ∉ G, ∀ y ∉ G,
    (∃ n : ℕ, DSRedWalk Oᶜ x n y ∧ (n:ℝ) ≤ K * (dsL1 x y:ℝ)) ∧
    (∀ n : ℕ, DSCostWalk O x n y → (dsL1 x y:ℝ) ≤ K * (n:ℝ))

/-- Two repairs at one actual exterior excursion. Red is spliced from
old to new; zero-cost blue routes are converted from new to old.
The callers must instantiate these local hypotheses geometrically. -/
structure DSPortalPair {d : ℕ} (O O' G' : Set (Lattice d)) (num den : ℕ) : Prop where
  red : ∀ a b c k, DSOpenExcursion ExternalAdjacent Oᶜ G'ᶜ (fun _ _ => 1) a k b →
    ExternalAdjacent b c → c ∉ O → c ∉ G' →
    ∃ m, DSGraphRoute ExternalAdjacent O'ᶜ (fun _ _ => 1) a m c ∧ den*m ≤ num*(k+1)
  blue : ∀ a b c k, DSOpenExcursion ExternalAdjacent univ G'ᶜ (dsOuterEdgeCost O') a k b →
    ExternalAdjacent b c → c ∉ G' →
    ∃ m, DSGraphRoute ExternalAdjacent univ (dsOuterEdgeCost O) a m c ∧
      den*m ≤ num*(k+dsOuterEdgeCost O' b c)

theorem ds_portal_pair_updates_metric {d : ℕ} {O O' G G' : Set (Lattice d)}
    {num den : ℕ} (hden : 0 < den) (hO : O' ⊆ G') (hG : G ⊆ G')
    {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e) (hRatio : (num:ℝ)/(den:ℝ) ≤ 1+e)
    (hOld : DSStageMetric O G K) (hpair : DSPortalPair O O' G' num den) :
    DSStageMetric O' G' ((1+e)*K) := by
  intro x hx y hy
  have hOld' := hOld x (fun h => hx (hG h)) y (fun h => hy (hG h))
  have hden' : (0:ℝ) < den := by exact_mod_cast hden
  have hc (m n : ℕ) (h : den*m ≤ num*n) : (m:ℝ) ≤ (1+e)*(n:ℝ) := by
    have hh : (den:ℝ)*(m:ℝ) ≤ (num:ℝ)*(n:ℝ) := by exact_mod_cast h
    have hs := (le_div_iff₀ hden').2 (show (m:ℝ)*(den:ℝ) ≤ (num:ℝ)*(n:ℝ) by simpa [mul_comm] using hh)
    rw [mul_div_assoc, show (num:ℝ)*((n:ℝ)/(den:ℝ)) = (num:ℝ)/(den:ℝ)*(n:ℝ) by ring] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hRatio (by positivity))
  constructor
  · obtain ⟨n,hp,hN⟩ := hOld'.1
    obtain ⟨m,hm,hm'⟩ := ds_graphRoute_portal_transfer ExternalAdjacent Oᶜ O'ᶜ G'ᶜ
      (fun _ _ => 1) (fun _ _ => 1) num den
      (fun v hv h => hv.2 (hO h)) hpair.red hx hy (ds_graphRoute_of_redWalk hp)
    refine ⟨m,ds_redWalk_of_graphRoute hm,?_⟩
    calc
      (m:ℝ) ≤ (1+e)*(n:ℝ) := hc m n hm'
      _ ≤ (1+e)*(K*(dsL1 x y:ℝ)) := mul_le_mul_of_nonneg_left hN (by linarith)
      _ = _ := by ring
  · intro n hp
    obtain ⟨m,hm,hm'⟩ := ds_graphRoute_portal_transfer ExternalAdjacent univ univ G'ᶜ
      (dsOuterEdgeCost O') (dsOuterEdgeCost O) num den (subset_univ _)
      (fun a b c k hp he _ h => hpair.blue a b c k hp he h) hx hy (ds_graphRoute_of_costWalk hp)
    calc
      (dsL1 x y:ℝ) ≤ K*(m:ℝ) := hOld'.2 m (ds_costWalk_of_graphRoute hm)
      _ ≤ K*((1+e)*(n:ℝ)) := mul_le_mul_of_nonneg_left (hc m n hm') hK
      _ = _ := by ring

theorem ds_stage_metric_empty {d : ℕ} (G : Set (Lattice d)) :
    DSStageMetric (∅ : Set (Lattice d)) G 1 := by
  intro x _ y _
  constructor
  · exact ⟨dsL1 x y,ds_redWalk_mono (by simp) (ds_rectangular_walk x y),by simp⟩
  · intro n p
    have hp (y n) (p : DSCostWalk (∅ : Set (Lattice d)) x n y) : dsL1 x y ≤ n := by
      induction p with
      | refl => simp [ds_l1_self]
      | @step n y z _ he ih =>
        have hh := ds_l1_triangle x y z
        rw [ds_adjacent_l1 he] at hh
        simp [dsOuterEdgeCost]
        omega
    rw [one_mul]
    exact_mod_cast hp y n p

#print axioms ds_portal_pair_updates_metric
end SIR
