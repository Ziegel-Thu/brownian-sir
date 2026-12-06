import DSConcreteDistortion

noncomputable section
open Classical Set
namespace SIR

theorem ds_graphRoute_of_redWalk {d : ℕ} {V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk V x n y) :
    DSGraphRoute ExternalAdjacent V (fun _ _ => 1) x n y := by
  induction p with
  | refl hx => exact .refl hx
  | step _ he hz ih => exact .step ih he hz

theorem ds_redWalk_of_graphRoute {d : ℕ} {V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ}
    (p : DSGraphRoute ExternalAdjacent V (fun _ _ => 1) x n y) :
    DSRedWalk V x n y := by
  induction p with
  | refl hx => exact .refl hx
  | step _ he hz ih => exact .step ih he hz

theorem ds_graphRoute_of_costWalk {d : ℕ} {D : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSCostWalk D x n y) :
    DSGraphRoute ExternalAdjacent univ (dsOuterEdgeCost D) x n y := by
  induction p with
  | refl => exact .refl (mem_univ _)
  | step _ he ih => exact .step ih he (mem_univ _)

theorem ds_costWalk_of_graphRoute {d : ℕ} {D V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ}
    (p : DSGraphRoute ExternalAdjacent V (dsOuterEdgeCost D) x n y) :
    DSCostWalk D x n y := by
  induction p with
  | refl _ => exact .refl
  | step _ he hz ih => exact .step ih he

theorem ds_costWalk_of_redWalk {d : ℕ} {D V : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk V x n y) :
    ∃ m ≤ n, DSCostWalk D x m y := by
  obtain ⟨m,hm,hm'⟩ := ds_graphRoute_mono_weight (V := V) (W := univ)
    (u := dsOuterEdgeCost D) (w := fun _ _ => 1) (subset_univ V)
    (by intro a _ b _ _; unfold dsOuterEdgeCost; split <;> omega)
    (ds_graphRoute_of_redWalk p)
  exact ⟨m,hm,ds_costWalk_of_graphRoute hm'⟩

theorem ds_open_excursion_enter {d : ℕ} {V E : Set (Lattice d)}
    {w : Lattice d → Lattice d → ℕ} {a y : Lattice d} {n : ℕ}
    (p : DSOpenExcursion ExternalAdjacent V E w a n y) :
    (a = y ∧ n = 0 ∧ a ∈ E) ∨
    ∃ z ∈ V \ E, ExternalAdjacent a z ∧ ExternalConnectedIn (V \ E) z y := by
  induction p with
  | refl _ hx => exact Or.inl ⟨rfl,rfl,hx⟩
  | @step n u v p he hv hvE ih =>
    rcases ih with ⟨rfl,_,_⟩ | ⟨z,hz,he',hp⟩
    · exact Or.inr ⟨v,⟨hv,hvE⟩,he,.refl v ⟨hv,hvE⟩⟩
    · exact Or.inr ⟨z,hz,he',.step hp he ⟨hv,hvE⟩⟩

theorem ds_open_excursion_start {α : Type*} {e : α → α → Prop} {V E : Set α}
    {w : α → α → ℕ} {a y : α} {n : ℕ} (p : DSOpenExcursion e V E w a n y) : a ∈ V ∩ E := by
  induction p with
  | refl hv he => exact ⟨hv,he⟩
  | step _ _ _ _ ih => exact ih

/-- Both portals of a nontrivial excursion border one actual guarded
component, irrespective of the underlying weight or the red-allowed set. -/
theorem ds_excursion_same_guard_component {d : ℕ} {V B : Set (Lattice d)}
    {w : Lattice d → Lattice d → ℕ} {a y b : Lattice d} {n : ℕ}
    (p : DSOpenExcursion ExternalAdjacent V Bᶜ w a n y)
    (he : ExternalAdjacent y b) (hb : b ∉ B) :
    (a = y ∧ n = 0 ∧ a ∉ B) ∨
    ∃ z ∈ B, a ∈ dsOuterBoundary {u | ExternalConnectedIn B z u} ∧
      b ∈ dsOuterBoundary {u | ExternalConnectedIn B z u} := by
  rcases ds_open_excursion_enter p with h | ⟨z,hz,haz,hzy⟩
  · exact Or.inl h
  · have haE : a ∉ B := (ds_open_excursion_start p).2
    have hzB : z ∈ B := Classical.not_not.mp hz.2
    have hzy' := ds_conn_mono (fun _ hu => Classical.not_not.mp hu.2) hzy
    refine Or.inr ⟨z,hzB,?_,?_⟩
    · refine ⟨?_,z,.refl z hzB,ds_adjacent_symm haz⟩
      intro h
      have hn : a ∈ B := by cases h <;> assumption
      exact haE hn
    · refine ⟨?_,y,hzy',he⟩
      intro h
      have hn : b ∈ B := by cases h <;> assumption
      exact hb hn

#print axioms ds_graphRoute_of_costWalk
#print axioms ds_excursion_same_guard_component
end SIR
