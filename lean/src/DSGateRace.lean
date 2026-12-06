import DSRestrictedAncestry
import DSLargeComponents

noncomputable section
open Classical Set
namespace SIR

theorem ds_restricted_horizon_mono {d : ℕ} {κ : ℝ} {S M : Set (Lattice d)}
    {h : ExternalSSPInput d} {T U : ℝ}
    (ha : DSRestrictedSSP κ S M h T) (hUT : U ≤ T) :
    DSRestrictedSSP κ S M h U where
  red_clock_pos := ha.red_clock_pos
  blue_clock_slow := ha.blue_clock_slow
  ratio := ha.ratio
  clocks := ha.clocks
  time_nonneg := ha.time_nonneg
  first_arrival := fun x hx y hy t ht => ha.first_arrival x hx y hy t (ht.trans hUT)
  predecessor := fun y hy t ht => ha.predecessor y hy t (ht.trans hUT)
  blue_rule := fun y hy t ht => ha.blue_rule y hy t (ht.trans hUT)
  causal_wf := ha.causal_wf
  simultaneous := fun x hx y hy t ht => ha.simultaneous x hx y hy t (ht.trans hUT)
  finite_time := ha.finite_time

/-- A strict race at each vertex of the gate guarantees that blue never
occupies the gate, even if the witness process is only known up to T. -/
theorem ds_restricted_gate_race {d : ℕ} {κ : ℝ} {S M G W : Set (Lattice d)}
    {h : ExternalSSPInput d} {T A : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hWM : W ⊆ M) (hGW : G ⊆ W) (z : Lattice d)
    {s : ℝ} (hz : h.time z = some s) (hsA : s ≤ A)
    (m : ℕ)
    (hwalk : ∀ y ∈ G, ∃ n ≤ m, DSRedWalk W z n y)
    (hdelay : ∀ y ∈ W, y ∉ dsBlueAt h (min T (A + m*h.r))) :
    Disjoint G (dsBlueAt h T) := by
  apply disjoint_left.mpr
  intro y hy hyB
  let deadline := A + (m:ℝ)*h.r
  by_cases hT : T ≤ deadline
  · apply hdelay y (hGW hy)
    rwa [min_eq_left hT]
  · have hD : deadline ≤ T := le_of_not_ge hT
    have hsafe : ∀ y ∈ W, y ∉ dsBlueAt h deadline := by
      intro y hy
      simpa [deadline,min_eq_right hD] using hdelay y hy
    obtain ⟨n,hn,hp⟩ := hwalk y hy
    have hn' : (n:ℝ) ≤ m := by exact_mod_cast hn
    have hnr := mul_le_mul_of_nonneg_right hn' ha.red_clock_pos.le
    have hsp : s + (n:ℝ)*h.r ≤ deadline := by dsimp [deadline]; linarith
    obtain ⟨_,_,_,hnot⟩ := ds_red_walk_arrival (ds_restricted_horizon_mono ha hD)
      hWM hsafe hp s hz hsp
    exact hnot hyB.1

theorem ds_restricted_one_scale_gate_delay {d : ℕ} {κ : ℝ} {S M W : Set (Lattice d)}
    {h : ExternalSSPInput d} {T A : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hWM : W ⊆ M) (m l : ℕ)
    (hseed : ∀ x ∈ S ∩ M, ∀ u, h.time x = some u → A ≤ u)
    (hsep : ∀ x ∈ S ∩ M, ∀ y ∈ W, l ≤ dsL1 x y)
    (hfast : (m:ℝ)*h.r < (l:ℝ)*h.ξ) :
    ∀ y ∈ W, y ∉ dsBlueAt h (min T (A + m*h.r)) := by
  rintro y hy ⟨hyb,t,ht,he⟩
  obtain ⟨x,hx,u,_,_,hu,hdist⟩ :=
    ds_restricted_blue_seed_delay ha (hWM hy) (ht.trans (min_le_left ..)) he hyb
  have hlay : A ≤ u := hseed x hx u hu
  have hl : (l:ℝ) ≤ (dsL1 x y:ℝ) := by exact_mod_cast hsep x hx y hy
  have hl' := mul_le_mul_of_nonneg_right hl (ha.red_clock_pos.trans ha.blue_clock_slow).le
  have hfair := ht.trans (min_le_right ..)
  linarith

theorem ds_restricted_containment_by_gate {d : ℕ} {κ : ℝ} {S M C G : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hS : S ∩ M ⊆ C)
    (hgate : ∀ x ∈ C, ∀ y ∈ M, ExternalAdjacent x y → y ∉ C → y ∈ G)
    (hdisj : Disjoint G (dsBlueAt h T)) :
    dsBlueAt h T ∩ M ⊆ C := by
  have hξ := ha.red_clock_pos.trans ha.blue_clock_slow
  have go (n : ℕ) (y : Lattice d) (t : ℝ) (hy : y ∈ M) (ht : t ≤ T)
      (hyt : h.time y = some t) (hb : h.blue y) (hn : t < (n:ℝ)*h.ξ) :
      y ∈ C := by
    induction n generalizing y t with
    | zero =>
      norm_num at hn
      exact (not_lt_of_ge (ha.time_nonneg y t hyt) hn).elim
    | succ n ih =>
      by_cases hs : y ∈ S
      · exact hS ⟨hs,hy⟩
      · obtain ⟨x,hx,u,he,hbx,hux,htu⟩ := ds_restricted_blue_parent ha hy ht hyt hb hs
        have hu : u ≤ t := by linarith
        have hnn : u < (n:ℝ)*h.ξ := by
          rw [Nat.cast_succ,add_mul,one_mul,htu] at hn
          exact (add_lt_add_iff_right _).mp hn
        have hxC := ih x u hx (hu.trans ht) hux hbx hnn
        by_contra hnC
        exact disjoint_left.mp hdisj (hgate x hxC y hy he hnC) ⟨hb,t,ht,hyt⟩
  rintro y ⟨⟨hb,t,ht,hyt⟩,hy⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t / h.ξ)
  exact go n y t hy ht hyt hb ((div_lt_iff₀ hξ).mp hn)

#print axioms ds_restricted_gate_race
#print axioms ds_restricted_one_scale_gate_delay
#print axioms ds_restricted_containment_by_gate
end SIR
