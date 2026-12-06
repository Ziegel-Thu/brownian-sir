import DSDetourPortals

noncomputable section
open Classical Set
namespace SIR

def DSExteriorPortal {α : Type*} (e : α → α → Prop) (B : Set α) (x : α) : Prop :=
  x ∉ B ∧ ∃ y ∈ B, e x y ∨ e y x

theorem ds_graphRoute_mono_weight {α : Type*} {e : α → α → Prop}
    {V W : Set α} {u w : α → α → ℕ} {x y : α} {n : ℕ}
    (hVW : V ⊆ W) (hle : ∀ a ∈ V, ∀ b ∈ V, e a b → u a b ≤ w a b)
    (p : DSGraphRoute e V w x n y) :
    ∃ m ≤ n, DSGraphRoute e W u x m y := by
  induction p with
  | refl hx => exact ⟨0,le_rfl,.refl (hVW hx)⟩
  | @step n a b p he hb ih =>
    obtain ⟨m,hm,hw⟩ := ih
    exact ⟨m+u a b,Nat.add_le_add hm (hle a (ds_graphRoute_end p) b hb he),
      .step hw he (hVW hb)⟩

/-- First entry and last exit of an arbitrary obstacle. Both retained
portions avoid it and the sum of their weights never exceeds the input
weight. Repeated entries need only a single repair. -/
theorem ds_graphRoute_first_last_portals {α : Type*} (e : α → α → Prop)
    (V B : Set α) (w : α → α → ℕ) {x y : α} (hx : x ∉ B) (hy : y ∉ B)
    {n : ℕ} (p : DSGraphRoute e V w x n y) :
    DSGraphRoute e (V \ B) w x n y ∨
    ∃ a b l r, DSExteriorPortal e B a ∧ DSExteriorPortal e B b ∧
      DSGraphRoute e (V \ B) w x l a ∧ DSGraphRoute e (V \ B) w b r y ∧ l+r ≤ n := by
  have go (y n) (p : DSGraphRoute e V w x n y) :
      DSGraphRoute e (V \ B) w x n y ∨
      ∃ a l, DSExteriorPortal e B a ∧ DSGraphRoute e (V \ B) w x l a ∧ l ≤ n ∧
        (y ∉ B → ∃ b r, DSExteriorPortal e B b ∧ DSGraphRoute e (V \ B) w b r y ∧ l+r ≤ n) := by
    induction p with
    | refl hxV => exact Or.inl (.refl ⟨hxV,hx⟩)
    | @step n y z p he hzV ih =>
      rcases ih with hp | ⟨a,l,ha,hl,hln,hprev⟩
      · have hyB : y ∉ B := (ds_graphRoute_end hp).2
        by_cases hzB : z ∈ B
        · exact Or.inr ⟨y,n,⟨hyB,z,hzB,Or.inl he⟩,hp,by omega,
            fun h => (h hzB).elim⟩
        · exact Or.inl (.step hp he ⟨hzV,hzB⟩)
      · refine Or.inr ⟨a,l,ha,hl,by omega,?_⟩
        intro hzB
        by_cases hyB : y ∈ B
        · exact ⟨z,0,⟨hzB,y,hyB,Or.inr he⟩,.refl ⟨hzV,hzB⟩,by omega⟩
        · obtain ⟨b,r,hb,hr,hle⟩ := hprev hyB
          exact ⟨b,r+w y z,hb,.step hr he ⟨hzV,hzB⟩,by omega⟩
  rcases go y n p with hp | ⟨a,l,ha,hl,_,hprev⟩
  · exact Or.inl hp
  · obtain ⟨b,r,hb,hr,hle⟩ := hprev hy
    exact Or.inr ⟨a,b,l,r,ha,hb,hl,hr,hle⟩

/-- Add at most L once for a connected obstacle, regardless of how often a
walk reenters it. Used in both directions of the red / compressed metric
comparison by choosing source and target edge costs differently. -/
theorem ds_graphRoute_repair_one {α : Type*} (e : α → α → Prop)
    (V W B : Set α) (w v : α → α → ℕ) (L : ℕ)
    (hVW : V \ B ⊆ W)
    (hedge : ∀ a ∈ V \ B, ∀ b ∈ V \ B, e a b → v a b ≤ w a b)
    (hRepair : ∀ a ∈ V, ∀ b ∈ V, DSExteriorPortal e B a → DSExteriorPortal e B b →
      ∃ m ≤ L, DSGraphRoute e W v a m b)
    {x y : α} (hx : x ∉ B) (hy : y ∉ B) {n : ℕ} (p : DSGraphRoute e V w x n y) :
    ∃ m ≤ n+L, DSGraphRoute e W v x m y := by
  rcases ds_graphRoute_first_last_portals e V B w hx hy p with hp |
    ⟨a,b,l,r,ha,hb,hl,hr,hle⟩
  · obtain ⟨m,hm,hp⟩ := ds_graphRoute_mono_weight hVW hedge hp
    exact ⟨m,by omega,hp⟩
  · have haV := (ds_graphRoute_end hl).1
    have hStart (b y n) (hr : DSGraphRoute e (V \ B) w b n y) : b ∈ V := by
      induction hr with
      | refl h => exact h.1
      | step _ _ _ ih => exact ih
    obtain ⟨m,hm,hmid⟩ := hRepair a haV b (hStart b y r hr) ha hb
    obtain ⟨l',hl',hpl⟩ := ds_graphRoute_mono_weight hVW hedge hl
    obtain ⟨r',hr',hpr⟩ := ds_graphRoute_mono_weight hVW hedge hr
    exact ⟨(l'+m)+r',by omega,ds_graphRoute_append (ds_graphRoute_append hpl hmid) hpr⟩

#print axioms ds_graphRoute_first_last_portals
#print axioms ds_graphRoute_repair_one
end SIR
