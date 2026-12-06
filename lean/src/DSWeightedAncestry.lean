import DSTimelyBlueInlet

noncomputable section
open Classical Set
namespace SIR

def dsOuterEdgeCost {d : ℕ} (D : Set (Lattice d)) (x y : Lattice d) : ℕ :=
  if x ∈ D ∨ y ∈ D then 0 else 1

inductive DSCostWalk {d : ℕ} (D : Set (Lattice d)) (x : Lattice d) :
    ℕ → Lattice d → Prop
  | refl : DSCostWalk D x 0 x
  | step {n y z} : DSCostWalk D x n y → ExternalAdjacent y z →
      DSCostWalk D x (n + dsOuterEdgeCost D y z) z

theorem ds_costWalk_append {d : ℕ} {D : Set (Lattice d)}
    {x y z : Lattice d} {n m : ℕ} (p : DSCostWalk D x n y) (q : DSCostWalk D y m z) :
    DSCostWalk D x (n+m) z := by
  induction q with
  | refl => simpa using p
  | step _ he ih => simpa [Nat.add_assoc] using DSCostWalk.step ih he

theorem ds_costWalk_zero_inside {d : ℕ} {D A : Set (Lattice d)} {x y : Lattice d}
    (hAD : A ⊆ D) (hxy : ExternalConnectedIn A x y) :
    DSCostWalk D x 0 y := by
  induction hxy with
  | refl _ => exact .refl
  | step _ he hb ih => simpa [dsOuterEdgeCost, hAD hb] using DSCostWalk.step ih he

theorem ds_costWalk_jump {d : ℕ} {D A : Set (Lattice d)} {x z y : Lattice d}
    (hAD : A ⊆ D) (hz : z ∈ A) (he : ExternalAdjacent x z)
    (hxy : ExternalConnectedIn A z y) : DSCostWalk D x 0 y := by
  have p : DSCostWalk D x 0 z := by
    simpa [dsOuterEdgeCost, hAD hz] using DSCostWalk.step (.refl : DSCostWalk D x 0 x) he
  simpa using ds_costWalk_append p (ds_costWalk_zero_inside hAD hxy)

/-- Trace a blue site backwards while staying outside every older inner.
Older outer shields may be crossed without counting their internal
steps, but an actual inlet must still precede the exit. -/
theorem ds_restricted_weighted_ancestry {d : ℕ} {I : Type*} {κ : ℝ}
    {S M U : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M)
    (hseed : S ∩ M ⊆ U ∪ ⋃ i, C i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hlocal : ∀ i, ¬ D i ⊆ U → ∀ (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    {y : Lattice d} {t : ℝ} (hy : y ∈ M) (hyC : y ∉ ⋃ i, C i)
    (hyb : h.blue y) (hyt : h.time y = some t) (ht : t ≤ T) :
    ∃ x ∈ U ∩ M, x ∉ ⋃ i, C i ∧ ∃ u, h.blue x ∧ h.time x = some u ∧
      ∃ m : ℕ, DSCostWalk (⋃ i, D i) x m y ∧ u + (m:ℝ)*h.ξ ≤ t := by
  have hξ := ha.red_clock_pos.trans ha.blue_clock_slow
  have go (n : ℕ) (y : Lattice d) (t : ℝ) (hy : y ∈ M) (hyC : y ∉ ⋃ i, C i)
      (hyb : h.blue y) (hyt : h.time y = some t) (ht : t ≤ T)
      (hn : t < (n:ℝ)*h.ξ) :
      ∃ x ∈ U ∩ M, x ∉ ⋃ i, C i ∧ ∃ u, h.blue x ∧ h.time x = some u ∧
        ∃ m : ℕ, DSCostWalk (⋃ i, D i) x m y ∧ u + (m:ℝ)*h.ξ ≤ t := by
    induction n generalizing y t with
    | zero =>
      norm_num at hn
      exact (not_lt_of_ge (ha.time_nonneg y t hyt) hn).elim
    | succ n ih =>
      by_cases hyU : y ∈ U
      · exact ⟨y,⟨hyU,hy⟩,hyC,t,hyb,hyt,0,.refl,by simp⟩
      have hstep : ∃ p ∈ M, p ∉ ⋃ i, C i ∧ ∃ v, h.blue p ∧ h.time p = some v ∧
          ∃ k ≤ 1, DSCostWalk (⋃ i, D i) p k y ∧ v ≤ t - h.ξ := by
        by_cases hD : y ∈ ⋃ i, D i
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hD
          obtain ⟨p,hp,z,hz,he,v,hv,hpb,hpv⟩ :=
            ds_failed_old_capture_has_inlet ha (hDM i) (hlocal i (fun hh => hyU (hh hi)) h) hi
              (fun h => hyC (mem_iUnion.mpr ⟨i,h⟩)) hyb hyt ht
          have hpC : p ∉ ⋃ i, C i := by
            intro hc
            obtain ⟨j,hj⟩ := mem_iUnion.mp hc
            have hpj := hCD j hj
            have hij : i ≠ j := fun heq => hp.2 (heq.symm ▸ hpj)
            exact hsep i j hij p hpj z hz he
          have p0 := ds_costWalk_jump (subset_iUnion D i) hz he (hconn i z hz y hi)
          exact ⟨p,hp.1,hpC,v,hpb,hpv,0,by decide,p0,hv⟩
        · have hys : y ∉ S := fun hs => (hseed ⟨hs,hy⟩).elim hyU hyC
          obtain ⟨p,hp,v,he,hpb,hpv,hvt⟩ := ds_restricted_blue_parent ha hy ht hyt hyb hys
          have hpC : p ∉ ⋃ i, C i := by
            intro hc
            obtain ⟨i,hi⟩ := mem_iUnion.mp hc
            exact hD (mem_iUnion.mpr ⟨i,hnb i p y hi he⟩)
          let k := dsOuterEdgeCost (⋃ i, D i) p y
          have hk : k ≤ 1 := by dsimp [k,dsOuterEdgeCost]; split <;> omega
          have hw : DSCostWalk (⋃ i, D i) p k y := by
            simpa [k] using DSCostWalk.step (.refl : DSCostWalk (⋃ i, D i) p 0 p) he
          exact ⟨p,hp,hpC,v,hpb,hpv,k,hk,hw,by linarith⟩
      obtain ⟨p,hp,hpC,v,hpb,hpv,k,hk,hwalk,hv⟩ := hstep
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      have hvT : v ≤ T := by linarith
      have hvn : v < (n:ℝ)*h.ξ := by linarith
      obtain ⟨x,hx,hxC,u,hxb,hxu,m,hw,hu⟩ := ih p v hp hpC hpb hpv hvT hvn
      have hk' : (k:ℝ) ≤ 1 := by exact_mod_cast hk
      have hkξ := mul_le_mul_of_nonneg_right hk' hξ.le
      refine ⟨x,hx,hxC,u,hxb,hxu,m+k,ds_costWalk_append hw hwalk,?_⟩
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (t/h.ξ)
  exact go n y t hy hyC hyb hyt ht ((div_lt_iff₀ hξ).mp hn)

#print axioms ds_costWalk_append
#print axioms ds_restricted_weighted_ancestry
end SIR
