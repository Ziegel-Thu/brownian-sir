import DSWeightedGate

noncomputable section
open Classical Set
namespace SIR

/-- A graph walk with an explicit weight, actual permitted vertices and
an exact accumulated cost. -/
inductive DSGraphRoute {α : Type*} (e : α → α → Prop) (V : Set α)
    (w : α → α → ℕ) (x : α) : ℕ → α → Prop
  | refl : x ∈ V → DSGraphRoute e V w x 0 x
  | step {n y z} : DSGraphRoute e V w x n y → e y z → z ∈ V →
      DSGraphRoute e V w x (n+w y z) z

theorem ds_graphRoute_end {α : Type*} {e : α → α → Prop} {V : Set α}
    {w : α → α → ℕ} {x y : α} {n : ℕ} (p : DSGraphRoute e V w x n y) : y ∈ V := by
  cases p <;> assumption

theorem ds_graphRoute_append {α : Type*} {e : α → α → Prop} {V : Set α}
    {w : α → α → ℕ} {x y z : α} {n m : ℕ}
    (a : DSGraphRoute e V w x n y) (b : DSGraphRoute e V w y m z) :
    DSGraphRoute e V w x (n+m) z := by
  induction b with
  | refl _ => simpa using a
  | step _ he hv ih => simpa [Nat.add_assoc] using DSGraphRoute.step ih he hv

/-- From an exterior portal to an interior endpoint, with all steps
after the source strictly inside the guarded part. -/
inductive DSOpenExcursion {α : Type*} (e : α → α → Prop) (V E : Set α)
    (w : α → α → ℕ) (x : α) : ℕ → α → Prop
  | refl : x ∈ V → x ∈ E → DSOpenExcursion e V E w x 0 x
  | step {n y z} : DSOpenExcursion e V E w x n y → e y z → z ∈ V → z ∉ E →
      DSOpenExcursion e V E w x (n+w y z) z

/-- Multiplicative detour estimates need only be established for one
excursion at a time. This proof splits an actual walk at all exterior visits
and adds the cost inequalities; it needs neither geodesics nor finiteness of
the guard. The scale on the left is used for rational constants. -/
theorem ds_graphRoute_portal_transfer {α : Type*} (e : α → α → Prop) (V W E : Set α)
    (w v : α → α → ℕ) (num den : ℕ) (hWE : V ∩ E ⊆ W)
    (hRepair : ∀ a b c k, DSOpenExcursion e V E w a k b → e b c → c ∈ V → c ∈ E →
      ∃ m, DSGraphRoute e W v a m c ∧ den*m ≤ num*(k+w b c))
    {x y : α} (hx : x ∈ E) (hy : y ∈ E) {n : ℕ} (p : DSGraphRoute e V w x n y) :
    ∃ m, DSGraphRoute e W v x m y ∧ den*m ≤ num*n := by
  have go (y : α) (n : ℕ) (p : DSGraphRoute e V w x n y) :
      (y ∈ E → ∃ m, DSGraphRoute e W v x m y ∧ den*m ≤ num*n) ∧
      (y ∉ E → ∃ a m k j, DSGraphRoute e W v x m a ∧ den*m ≤ num*j ∧
        DSOpenExcursion e V E w a k y ∧ j+k = n) := by
    induction p with
    | refl h =>
      exact ⟨fun _ => ⟨0, .refl (hWE ⟨h,hx⟩), by simp⟩,fun hn => (hn hx).elim⟩
    | @step n y z p he hz ih =>
      have splitY : ∃ a m k j, DSGraphRoute e W v x m a ∧ den*m ≤ num*j ∧
          DSOpenExcursion e V E w a k y ∧ j+k = n := by
        by_cases hy : y ∈ E
        · obtain ⟨m,hm,hle⟩ := ih.1 hy
          exact ⟨y,m,0,n,hm,hle,.refl (ds_graphRoute_end p) hy,by simp⟩
        · exact ih.2 hy
      obtain ⟨a,m,k,j,hm,hle,hk,hkj⟩ := splitY
      constructor
      · intro hzE
        obtain ⟨q,hq,hql⟩ := hRepair a y z k hk he hz hzE
        refine ⟨m+q,ds_graphRoute_append hm hq,?_⟩
        rw [Nat.mul_add,← hkj, Nat.add_assoc, Nat.mul_add]
        exact Nat.add_le_add hle hql
      · intro hzE
        exact ⟨a,m,k+w y z,j,hm,hle,.step hk he hz hzE,by rw [← Nat.add_assoc,hkj]⟩
  exact (go y n p).1 hy

#print axioms ds_graphRoute_portal_transfer
end SIR
