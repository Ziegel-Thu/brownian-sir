import DSDetourFirstLast

noncomputable section
open Classical Set
namespace SIR

/-- A one-obstacle repair costing at most L produces a multiplicative
bound when touching the obstacle requires a paid prefix of length at
least delta. The no-contact case loses nothing. -/
theorem ds_graphRoute_repair_buffered {α : Type*} (e : α → α → Prop)
    (V W B : Set α) (w v : α → α → ℕ) (L delta : ℕ)
    (hVW : V \ B ⊆ W)
    (hedge : ∀ a ∈ V \ B, ∀ b ∈ V \ B, e a b → v a b ≤ w a b)
    (hRepair : ∀ a ∈ V, ∀ b ∈ V, DSExteriorPortal e B a → DSExteriorPortal e B b →
      ∃ m ≤ L, DSGraphRoute e W v a m b)
    {x y : α} (hx : x ∉ B) (hy : y ∉ B)
    (hbuffer : ∀ a l, DSExteriorPortal e B a → DSGraphRoute e (V \ B) w x l a →
      delta ≤ l)
    {n : ℕ} (p : DSGraphRoute e V w x n y) :
    ∃ m, DSGraphRoute e W v x m y ∧ delta*m ≤ (delta+L)*n := by
  rcases ds_graphRoute_first_last_portals e V B w hx hy p with hp |
    ⟨a,b,l,r,ha,hb,hl,hr,hle⟩
  · obtain ⟨m,hm,hp⟩ := ds_graphRoute_mono_weight hVW hedge hp
    exact ⟨m,hp,Nat.mul_le_mul (by omega) hm⟩
  · have haV := (ds_graphRoute_end hl).1
    have hStart (b y n) (hr : DSGraphRoute e (V \ B) w b n y) : b ∈ V := by
      induction hr with
      | refl h => exact h.1
      | step _ _ _ ih => exact ih
    obtain ⟨m,hm,hmid⟩ := hRepair a haV b (hStart b y r hr) ha hb
    obtain ⟨l',hl',hpl⟩ := ds_graphRoute_mono_weight hVW hedge hl
    obtain ⟨r',hr',hpr⟩ := ds_graphRoute_mono_weight hVW hedge hr
    have hd := hbuffer a l ha hl
    have hsum : (l'+m)+r' ≤ n+L := by omega
    refine ⟨_,ds_graphRoute_append (ds_graphRoute_append hpl hmid) hpr,?_⟩
    calc
      _ ≤ delta * (n+L) := Nat.mul_le_mul_left _ hsum
      _ = delta * n + L * delta := by ring
      _ ≤ delta*n + L*n := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (delta+L)*n := by ring

#print axioms ds_graphRoute_repair_buffered
end SIR
