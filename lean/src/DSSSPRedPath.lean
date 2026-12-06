import DSRestrictedSSP

noncomputable section
open Classical Set
namespace SIR

/-- A path whose endpoints and intermediate vertices stay in the prescribed
region. Length counts actual nearest-neighbor edges. -/
inductive DSRedWalk {d : ℕ} (W : Set (Lattice d)) (x : Lattice d) :
    ℕ → Lattice d → Prop
  | refl : x ∈ W → DSRedWalk W x 0 x
  | step {n y z} : DSRedWalk W x n y → ExternalAdjacent y z → z ∈ W →
      DSRedWalk W x (n+1) z

theorem ds_red_walk_arrival {d : ℕ} {κ : ℝ} {S M W : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hWM : W ⊆ M) (hSafe : ∀ y ∈ W, y ∉ dsBlueAt h T)
    {x y : Lattice d} {m : ℕ} (hwalk : DSRedWalk W x m y)
    (s : ℝ) (hs : h.time x = some s) (hT : s + m * h.r ≤ T) :
    ∃ u, h.time y = some u ∧ u ≤ s + m * h.r ∧ ¬ h.blue y := by
  induction hwalk with
  | refl hx =>
    have hsT : s ≤ T := by simpa using hT
    refine ⟨s,hs,by simp,fun hb => hSafe x hx ⟨hb,s,hsT,hs⟩⟩
  | @step n y z hy hyz hz ih =>
    have hyW : y ∈ W := by
      cases hy with
      | refl hx => exact hx
      | step _ _ hv => exact hv
    have hbudget : s + (n : ℝ) * h.r ≤ T := by
      push_cast at hT
      linarith [ha.red_clock_pos]
    obtain ⟨v,hv,hvle,hvb⟩ := ih hbudget
    have hclock := (ha.clocks y z hyz).2.1
    have hvT : v + h.R y z ≤ T := by
      push_cast at hT
      linarith
    have harr : h.arrives y z (v + h.R y z) :=
      ⟨hyz,v,hv,by simp [ExternalSSPInput.delay,hvb]⟩
    obtain ⟨u,hu,hule⟩ := ha.first_arrival y (hWM hyW) z (hWM hz) _ hvT harr
    refine ⟨u,hu,?_,fun hb => hSafe z hz ⟨hb,u,hule.trans hvT,hu⟩⟩
    push_cast
    linarith

#print axioms ds_red_walk_arrival
end SIR
