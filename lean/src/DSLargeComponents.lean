import DSFiniteScaleLocalization

noncomputable section
open Classical Set
namespace SIR

theorem ds_conn_iUnion {d : ℕ} {C : ℕ → Set (Lattice d)} (hC : Monotone C)
    {x y : Lattice d} (h : ExternalConnectedIn (⋃ n, C n) x y) :
    ∃ n, ExternalConnectedIn (C n) x y := by
  induction h with
  | refl hx =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ⟨n,.refl _ hn⟩
  | step _ ha hy ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    exact ⟨max m n,.step (ds_conn_mono (hC (le_max_left _ _)) hm) ha (hC (le_max_right _ _) hn)⟩

theorem ds_conn_trans {d : ℕ} {C : Set (Lattice d)} {x y z : Lattice d}
    (hxy : ExternalConnectedIn C x y) (hyz : ExternalConnectedIn C y z) :
    ExternalConnectedIn C x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hadj hw ih => exact .step ih hadj hw

theorem ds_conn_new_point {d : ℕ} {C D : Set (Lattice d)} {x y : Lattice d}
    (h : ExternalConnectedIn D x y) (hn : ¬ ExternalConnectedIn C x y) :
    ∃ z, ExternalConnectedIn D x z ∧ z ∉ C := by
  induction h with
  | refl hx => exact ⟨x,.refl x hx,fun hc => hn (.refl x hc)⟩
  | @step z w hz ha hw ih =>
    by_cases ho : ExternalConnectedIn C x z
    · exact ⟨w,.step hz ha hw,fun hc => hn (.step ho ha hc)⟩
    · exact ih ho

/-- If a component survives beyond every finite diameter, then every cutoff
has a later scale with a seed localized near its root at that scale. -/
theorem ds_late_witness_of_infinite_component {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d))
    (r u : ℕ → ℕ)
    (hball : ∀ n z y, y ∈ A n z → dsL1 y z ≤ u n)
    (hdiam : ∀ n x y, ExternalConnectedIn (dsFill (dsEngulfBefore N A S (n+1))) x y →
      dsL1 x y ≤ r n)
    (x : Lattice d) (hx : ¬ {y | ExternalConnectedIn (dsFill (dsEngulf N A S)) x y}.Finite)
    (k : ℕ) :
    ∃ n > k, ∃ z, z ∈ dsLatticeBox (r n+u n) x ∧ z ∈ dsLayer N S n := by
  let F (n : ℕ) := dsFill (dsEngulfBefore N A S n)
  have hF : Monotone F := fun _ _ hk => ds_fill_mono (ds_engulfBefore_mono N A S hk)
  have hsub : ¬ {y | ExternalConnectedIn (dsFill (dsEngulf N A S)) x y} ⊆
      (dsLatticeBox (r k) x : Set (Lattice d)) :=
    fun h => hx ((dsLatticeBox (r k) x).finite_toSet.subset h)
  obtain ⟨y,hy,hy'⟩ : ∃ y,
      ExternalConnectedIn (dsFill (dsEngulf N A S)) x y ∧ y ∉ dsLatticeBox (r k) x := by
    by_contra! he
    exact hsub (fun y hy => he y hy)
  rw [ds_engulf_iUnion,ds_fill_iUnion_nat _ (ds_engulfBefore_mono N A S)] at hy
  have he : ∃ n, ExternalConnectedIn (F n) x y := ds_conn_iUnion hF hy
  have hmin : k+1 < Nat.find he := by
    by_contra! h
    exact hy' (ds_l1_mem_box _ _ _ (hdiam k x y (ds_conn_mono (hF h) (Nat.find_spec he))))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find he ≠ 0)
  have hk : k < n := by omega
  have hnC : ExternalConnectedIn (F (n+1)) x y := by
    have h := Nat.find_spec he
    rwa [hn] at h
  have hn' : ¬ ExternalConnectedIn (F n) x y := Nat.find_min he (by omega)
  obtain ⟨v,hxv,hv⟩ := ds_conn_new_point hnC hn'
  obtain ⟨w,hw,hvw⟩ := ds_fill_new_witness
    (ds_engulfBefore_mono N A S (Nat.le_succ n)) v
    (by induction hxv with | refl h => exact h | step _ _ h _ => exact h) hv
  obtain ⟨z,hz,hwz⟩ := ds_engulfBefore_step_new N A S n w hw
  exact ⟨n,hk,z,ds_l1_mem_box _ _ _ ((ds_l1_triangle x w z).trans
    (Nat.add_le_add (hdiam n x w (ds_conn_trans hxv hvw)) (hball n z w hwz))),hz⟩

#print axioms ds_late_witness_of_infinite_component
end SIR
