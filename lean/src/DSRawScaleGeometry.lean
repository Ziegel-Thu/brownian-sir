import DSScaleIslands
import DSFiniteScaleLocalization

noncomputable section
open Classical Set
namespace SIR

def dsRawPrefix {d : ℕ} (u b : ℕ → ℕ) (S : Set (Lattice d)) (n : ℕ) : Set (Lattice d) :=
  dsEngulfBefore (dsLatticeAnnuli u) (fun k x => dsBall (b k) x) S n

theorem ds_rawPrefix_zero {d : ℕ} (u b : ℕ → ℕ) (S : Set (Lattice d)) :
    dsRawPrefix u b S 0 = ∅ := by
  ext y
  simp [dsRawPrefix,dsEngulfBefore]

theorem ds_rawPrefix_succ {d : ℕ} (u b : ℕ → ℕ) (S : Set (Lattice d)) (n : ℕ) :
    dsRawPrefix u b S (n+1) =
      dsRawPrefix u b S n ∪ dsCloud (dsLayer (dsLatticeAnnuli u) S n) (b n) := by
  ext y
  constructor
  · rintro ⟨k,hk,x,hx,hy⟩
    by_cases h : k < n
    · exact Or.inl ⟨k,h,x,hx,hy⟩
    · have he : k = n := by omega
      subst k
      exact Or.inr (mem_iUnion₂.mpr ⟨x,hx,hy⟩)
  · rintro (⟨k,hk,x,hx,hy⟩ | h)
    · exact ⟨k,hk.trans (Nat.lt_succ_self n),x,hx,hy⟩
    · obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp h
      exact ⟨n,Nat.lt_succ_self n,x,hx,hy⟩

/-- All raw components have their intended diameter bound, once the scale
inequalities are fixed. The same statement applies to star adjacency. -/
theorem ds_rawPrefix_diameter {d : ℕ} (u b R : ℕ → ℕ) (S : Set (Lattice d))
    (e : Lattice d → Lattice d → Prop) (t : ℕ)
    (hsym : Symmetric e) (hedge : ∀ x y, e x y → dsL1 x y ≤ t)
    (hclose : ∀ n, 2*(2*dsRadiusBudget u n) ≤ u n)
    (hsep : ∀ n, R n + 2*t + 2*b n ≤ u n)
    (hgrow : ∀ n, 2*dsRadiusBudget u n + 2*b n + 2*(R n+t) ≤ R (n+1))
    (n : ℕ) {x y : Lattice d} (h : DSPathIn e (dsRawPrefix u b S n) x y) :
    dsL1 x y ≤ R n := by
  induction n generalizing x y with
  | zero =>
    have hx := dsPathIn_start h
    rw [ds_rawPrefix_zero] at hx
    exact hx.elim
  | succ n ih =>
    rw [ds_rawPrefix_succ] at h
    exact (dsPathIn_cloud_merge _ _ _ _ (fun x hx y hy => ds_layer_gap u S n hx hy)
      (hclose n) e t (R n) _ hsym hedge (fun _ _ h => ih h) (hsep n) h).trans (hgrow n)

def DSStarAdjacent {d : ℕ} (x y : Lattice d) : Prop :=
  ∀ j, (x j-y j).natAbs ≤ 1

theorem ds_star_symm {d : ℕ} : Symmetric (@DSStarAdjacent d) := by
  intro x y h j
  simpa [← Int.natAbs_neg (x j-y j),neg_sub] using h j

theorem ds_star_l1 {d : ℕ} {x y : Lattice d} (h : DSStarAdjacent x y) : dsL1 x y ≤ d := by
  calc
    _ ≤ ∑ _j : Fin d, (1:ℕ) := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp

theorem ds_nn_star {d : ℕ} {x y : Lattice d} (h : ExternalAdjacent x y) :
    DSStarAdjacent x y := by
  obtain ⟨i,hi,hrest⟩ := h
  intro j
  by_cases h : j = i
  · subst j
    rcases hi with hi | hi <;> omega
  · rw [hrest j h,sub_self]
    decide

#print axioms ds_rawPrefix_diameter
#print axioms ds_star_l1
end SIR
