import DSWeightedAncestry

noncomputable section
open Classical Set
namespace SIR

/-- A real compressed blue walk, not an unweighted distance to an
arbitrary old seed, yields the strict gate deadline. -/
theorem ds_restricted_weighted_gate_delay {d : ℕ} {I : Type*} {κ : ℝ}
    {S M U W : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M)
    (hseed : S ∩ M ⊆ U ∪ ⋃ i, C i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hlocal : ∀ i, ¬ D i ⊆ U → ∀ (h : ExternalSSPInput d) T,
      DSRestrictedSSP κ (S ∩ D i) (D i) h T → dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T A : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hWM : W ⊆ M) (hWC : Disjoint W (⋃ i, C i))
    (hold : ∀ x ∈ M, ∀ u < A, h.blue x → h.time x = some u → x ∈ ⋃ i, C i)
    (m l : ℕ)
    (hgeo : ∀ x ∈ U ∩ M, ∀ y ∈ W, ∀ k, DSCostWalk (⋃ i, D i) x k y → l ≤ k)
    (hfast : (m:ℝ)*h.r < (l:ℝ)*h.ξ) :
    ∀ y ∈ W, y ∉ dsBlueAt h (min T (A+m*h.r)) := by
  rintro y hy ⟨hyb,t,ht,hyt⟩
  obtain ⟨x,hx,hxC,u,hxb,hxu,k,hwalk,hu⟩ := ds_restricted_weighted_ancestry
    C D hCD hDM hseed hnb hsep hconn hlocal ha (hWM hy)
    (disjoint_left.mp hWC hy) hyb hyt (ht.trans (min_le_left ..))
  have hstart : A ≤ u := le_of_not_gt fun hn => hxC (hold x hx.2 u hn hxb hxu)
  have hk : (l:ℝ) ≤ k := by exact_mod_cast hgeo x hx y hy k hwalk
  have hm := mul_le_mul_of_nonneg_right hk (ha.red_clock_pos.trans ha.blue_clock_slow).le
  have hD := ht.trans (min_le_right ..)
  linarith

#print axioms ds_restricted_weighted_gate_delay
end SIR
