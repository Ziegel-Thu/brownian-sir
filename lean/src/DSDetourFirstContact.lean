import DSDetourBridge

noncomputable section
open Classical Set
namespace SIR

/-- A path cannot exploit a distant cloud before paying the unchanged
weight of a prefix reaching its first entry portal. -/
theorem ds_graphRoute_first_contact {α : Type*} (e : α → α → Prop)
    (V B : Set α) (w : α → α → ℕ) {x y : α} (hx : x ∉ B)
    {n : ℕ} (p : DSGraphRoute e V w x n y) :
    DSGraphRoute e (V \ B) w x n y ∨
      ∃ a b k, b ∈ B ∧ e a b ∧ DSGraphRoute e (V \ B) w x k a ∧ k ≤ n := by
  induction p with
  | refl h => exact Or.inl (.refl ⟨h,hx⟩)
  | @step n y z p he hz ih =>
    rcases ih with hp | ⟨a,b,k,hb,hab,hp,hk⟩
    · by_cases he' : z ∈ B
      · exact Or.inr ⟨y,z,n,he',he,hp,by omega⟩
      · exact Or.inl (.step hp he ⟨hz,he'⟩)
    · exact Or.inr ⟨a,b,k,hb,hab,hp,by omega⟩

/-- Short-route confinement where a first entry has a certified cost strictly
larger than the allowed budget. The comparison applies to the actual
route; no geodesic existence assumption is needed. -/
theorem ds_graphRoute_avoid_of_first_cost {α : Type*} (e : α → α → Prop)
    (V B : Set α) (w : α → α → ℕ) {x y : α} (hx : x ∉ B)
    (N : ℕ) (hfirst : ∀ a b k, b ∈ B → e a b →
      DSGraphRoute e (V \ B) w x k a → N < k)
    {n : ℕ} (p : DSGraphRoute e V w x n y) (hn : n ≤ N) :
    DSGraphRoute e (V \ B) w x n y := by
  rcases ds_graphRoute_first_contact e V B w hx p with hp | ⟨a,b,k,hb,he,hp,hk⟩
  · exact hp
  · exact (not_lt_of_ge (hk.trans hn) (hfirst a b k hb he hp)).elim

#print axioms ds_graphRoute_avoid_of_first_cost
end SIR
