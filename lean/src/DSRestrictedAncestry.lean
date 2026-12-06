import DSSSPRedPath
import DSFillContinuity

noncomputable section
open Classical Set
namespace SIR

theorem ds_restricted_blue_parent {d : ℕ} {κ : ℝ} {S M : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    {y : Lattice d} {t : ℝ} (hy : y ∈ M) (ht : t ≤ T)
    (hytime : h.time y = some t) (hyblue : h.blue y) (hyseed : y ∉ S) :
    ∃ x ∈ M, ∃ u, ExternalAdjacent x y ∧ h.blue x ∧ h.time x = some u ∧
      t = u + h.ξ := by
  obtain ⟨x,hx,ha',hb⟩ := ((ha.blue_rule y hy t ht hytime).mp hyblue).resolve_left hyseed
  obtain ⟨he,u,hu,hu'⟩ := ha'
  exact ⟨x,hx,u,he,hb.1,hu,by simpa [ExternalSSPInput.delay,hb.1,hb.2] using hu'⟩

theorem ds_restricted_blue_seed_delay {d : ℕ} {κ : ℝ} {S M : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    {y : Lattice d} {t : ℝ} (hy : y ∈ M) (ht : t ≤ T)
    (hytime : h.time y = some t) (hyblue : h.blue y) :
    ∃ x ∈ S ∩ M, ∃ u ≤ t, h.blue x ∧ h.time x = some u ∧
      u + (dsL1 x y:ℝ)*h.ξ ≤ t := by
  have hξ := ha.red_clock_pos.trans ha.blue_clock_slow
  have go (n : ℕ) (y : Lattice d) (t : ℝ) (hy : y ∈ M) (ht : t ≤ T)
      (hyt : h.time y = some t) (hb : h.blue y) (hn : t < (n:ℝ)*h.ξ) :
      ∃ x ∈ S ∩ M, ∃ u ≤ t, h.blue x ∧ h.time x = some u ∧
        u + (dsL1 x y:ℝ)*h.ξ ≤ t := by
    induction n generalizing y t with
    | zero =>
      norm_num at hn
      exact (not_lt_of_ge (ha.time_nonneg y t hyt) hn).elim
    | succ n ih =>
      by_cases hs : y ∈ S
      · exact ⟨y,⟨hs,hy⟩,t,le_rfl,hb,hyt,by simp [ds_l1_self]⟩
      · obtain ⟨x,hx,u,he,hbx,hux,htu⟩ := ds_restricted_blue_parent ha hy ht hyt hb hs
        have hu : u ≤ t := by linarith
        have hnn : u < (n:ℝ)*h.ξ := by
          rw [Nat.cast_succ,add_mul,one_mul,htu] at hn
          exact (add_lt_add_iff_right _).mp hn
        obtain ⟨z,hz,v,hv,hbz,hvz,hEq⟩ := ih x u hx (hu.trans ht) hux hbx hnn
        have hdist : (dsL1 z y:ℝ) ≤ (dsL1 z x:ℝ) + 1 := by
          exact_mod_cast (ds_l1_triangle z x y).trans_eq (by rw [ds_adjacent_l1 he])
        have hm := mul_le_mul_of_nonneg_right hdist hξ.le
        rw [add_mul,one_mul] at hm
        exact ⟨z,hz,v,hv.trans hu,hbz,hvz,by linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t / h.ξ)
  exact go n y t hy ht hytime hyblue ((div_lt_iff₀ hξ).mp hn)

#print axioms ds_restricted_blue_seed_delay
end SIR
