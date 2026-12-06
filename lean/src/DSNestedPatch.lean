import DSNestedRestriction

noncomputable section
open Classical Set
namespace SIR

theorem ds_first_restricted_blue_violation {d : ℕ} {κ : ℝ} {S M C : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hb : ¬ dsBlueAt h T ∩ M ⊆ C) :
    ∃ x t, x ∈ M ∧ x ∉ C ∧ h.blue x ∧ h.time x = some t ∧ t ≤ T ∧
      ∀ y ∈ M, ∀ u, h.blue y → h.time y = some u → u < t → y ∈ C := by
  let V := (dsBlueAt h T ∩ M) ∩ Cᶜ
  have hV : V.Nonempty := by
    by_contra hn
    apply hb
    intro y hy
    by_contra hyc
    exact hn ⟨y,hy,hyc⟩
  have hF : V.Finite := (ha.finite_time T).subset (fun x hx => by
    obtain ⟨⟨_,t,ht,he⟩,hM⟩ := hx.1
    exact ⟨hM,t,he,ht⟩)
  let f (x : Lattice d) : ℝ := (h.time x).getD 0
  let U := hF.toFinset.image f
  have hU : U.Nonempty := by
    obtain ⟨x,hx⟩ := hV
    exact ⟨f x,Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hx)⟩
  obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp (U.min'_mem hU)
  have hx' := hF.mem_toFinset.mp hx
  obtain ⟨⟨hxb,t,ht,hxt⟩,hxM⟩ := hx'.1
  refine ⟨x,t,hxM,hx'.2,hxb,hxt,ht,?_⟩
  intro y hyM u hyb hyu hut
  by_contra hyc
  have hyV : y ∈ V := ⟨⟨⟨hyb,u,hut.le.trans ht,hyu⟩,hyM⟩,hyc⟩
  have hle := U.min'_le (f y) (Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hyV))
  rw [← hfx] at hle
  have hTU : t ≤ u := by simpa [f,hxt,hyu] using hle
  exact (not_le_of_gt hut) hTU

/-- The first-escape patching argument also works inside an already
restricted macro-domain, without assuming a full process extension. -/
theorem ds_nested_local_patch {d : ℕ} {I : Type*} {κ : ℝ}
    {S M : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M)
    (hseed : S ∩ M ⊆ ⋃ i, C i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hlocal : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T) :
    dsBlueAt h T ∩ M ⊆ ⋃ i, C i := by
  by_contra hb
  obtain ⟨x,t,hxM,hxc,hxb,hxt,htT,hbefore⟩ := ds_first_restricted_blue_violation ha hb
  have hCset : (⋃ i, C i) ⊆ ⋃ i, D i := iUnion_mono hCD
  have hslow := ha.red_clock_pos.trans ha.blue_clock_slow
  have hBlueInD : dsBlueAt h t ∩ M ⊆ ⋃ i, D i := by
    rintro y ⟨⟨hyb,u,hu,huy⟩,hyM⟩
    by_cases hys : y ∈ S
    · exact hCset (hseed ⟨hys,hyM⟩)
    · obtain ⟨p,hp,v,hpy,hpb,hpv,he⟩ :=
        ds_restricted_blue_parent ha hyM (hu.trans htT) huy hyb hys
      have hv : v < t := by linarith
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hbefore p hp v hpb hpv hv)
      exact mem_iUnion.mpr ⟨i,hnb i p y hi hpy⟩
  have hxBlue : x ∈ dsBlueAt h t := ⟨hxb,t,le_rfl,hxt⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hBlueInD ⟨hxBlue,hxM⟩)
  have hcut : ∀ p ∈ M \ D i, ∀ q ∈ D i, ExternalAdjacent p q → p ∉ dsBlueAt h t := by
    intro p hp q hq he hpB
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hBlueInD ⟨hpB,hp.1⟩)
    have hij : i ≠ j := fun heq => hp.2 (heq.symm ▸ hj)
    exact (hsep i j hij p hj q hq) he
  have hR := ds_restrict_restricted_without_blue_inlet (ds_restricted_horizon_mono ha htT)
    (hDM i) hcut
  exact hxc (mem_iUnion.mpr ⟨i,hlocal i h t hR ⟨hxBlue,hi⟩⟩)

/-- Older patches already apply before a fresh seed first becomes occupied.
The original trajectory is restricted, never restarted with different clocks. -/
theorem ds_nested_old_capture_before_first_fresh_seed {d : ℕ} {I : Type*} {κ : ℝ}
    {S Snew M : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M)
    (hseed : S ∩ M ⊆ ⋃ i, C i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hlocal : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T A : ℝ}
    (ha : DSRestrictedSSP κ (S ∪ Snew) M h T)
    (hFresh : ∀ y ∈ M, ∀ t, h.time y = some t → y ∈ Snew → A ≤ t) :
    ∀ y ∈ M, ∀ t ≤ T, t < A → h.blue y → h.time y = some t → y ∈ ⋃ i, C i := by
  intro y hy t ht htA hyb hyt
  have hR := ds_restricted_horizon_mono ha ht
  have hS : DSRestrictedSSP κ S M h t := ds_restricted_seed_congr hR (by
    intro z hz u hu he
    constructor
    · rintro (hs | hf)
      · exact hs
      · exact (not_lt_of_ge (hFresh z hz u he hf) (hu.trans_lt htA)).elim
    · exact Or.inl)
  exact ds_nested_local_patch C D hCD hDM hseed hnb hsep hlocal hS
    ⟨⟨hyb,t,le_rfl,hyt⟩,hy⟩

#print axioms ds_nested_old_capture_before_first_fresh_seed
#print axioms ds_nested_local_patch
end SIR
