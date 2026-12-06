import DSLocalPatch

noncomputable section
open Classical Set
namespace SIR

theorem ds_restricted_seed_congr {d : ℕ} {κ : ℝ} {S S' M : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ}
    (hSSP : DSRestrictedSSP κ S M h T)
    (hag : ∀ y ∈ M, ∀ t ≤ T, h.time y = some t → (y ∈ S ↔ y ∈ S')) :
    DSRestrictedSSP κ S' M h T where
  red_clock_pos := hSSP.red_clock_pos
  blue_clock_slow := hSSP.blue_clock_slow
  ratio := hSSP.ratio
  clocks := hSSP.clocks
  time_nonneg := hSSP.time_nonneg
  first_arrival := hSSP.first_arrival
  predecessor := hSSP.predecessor
  blue_rule := fun y hy t ht he =>
    (hSSP.blue_rule y hy t ht he).trans (or_congr (hag y hy t ht he) Iff.rfl)
  causal_wf := hSSP.causal_wf
  simultaneous := hSSP.simultaneous
  finite_time := hSSP.finite_time

theorem ds_patch_local_capture_prefix {d : ℕ} {I : Type*} (κ : ℝ)
    (S S' : Set (Lattice d)) (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i)
    (hseed : S' ⊆ ⋃ i, C i)
    (h0 : (0 : Lattice d) ∉ ⋃ i, D i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hlocal : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S' ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    (h : ExternalSSPInput d) (ha : ExternalSSPAdmissible κ S h) (T : ℝ)
    (hag : ∀ y t, t ≤ T → h.time y = some t → (y ∈ S ↔ y ∈ S')) :
    dsBlueAt h T ⊆ ⋃ i, C i := by
  by_contra hb
  obtain ⟨x,t,hxc,hxb,hxt,htT,hbefore⟩ := ds_first_blue_violation ha hb
  have hCset : (⋃ i, C i) ⊆ ⋃ i, D i := iUnion_mono hCD
  have hslow : 0 < h.ξ := ha.2.1.trans ha.2.2.1
  have hBlueInD : dsBlueAt h t ⊆ ⋃ i, D i := by
    rintro y ⟨hyb,u,hu,huy⟩
    by_cases hys : y ∈ S
    · exact hCset (hseed ((hag y u (hu.trans htT) huy).mp hys))
    · obtain ⟨p,v,hpy,hpb,hpv,_,he⟩ := ds_blue_has_slow_parent ha huy hyb hys
      have hv : v < t := by linarith
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hbefore p v hpb hpv hv)
      exact mem_iUnion.mpr ⟨i,hnb i p y hi hpy⟩
  have hxBlue : x ∈ dsBlueAt h t := ⟨hxb,t,le_rfl,hxt⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hBlueInD hxBlue)
  have hcut : ∀ p ∉ D i, ∀ q ∈ D i, ExternalAdjacent p q → p ∉ dsBlueAt h t := by
    intro p hp q hq he hpB
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hBlueInD hpB)
    have hij : i ≠ j := fun heq => hp (heq.symm ▸ hj)
    exact (hsep i j hij p hj q hq) he
  have hR := ds_restrict_without_blue_inlet ha t
    (fun hZ => h0 (mem_iUnion.mpr ⟨i,hZ⟩)) hcut
  have hR' : DSRestrictedSSP κ (S' ∩ D i) (D i) h t :=
    ds_restricted_seed_congr hR (fun y _ v hv he => and_congr (hag y v (hv.trans htT) he) Iff.rfl)
  exact hxc (mem_iUnion.mpr ⟨i,hlocal i h t hR' ⟨hxBlue,hi⟩⟩)

def dsSeedsThrough {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (K : ℕ) : Set (Lattice d) :=
  {x | ∃ n ≤ K, x ∈ dsLayer N S n}

theorem ds_seedsThrough_subset {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (K : ℕ) : dsSeedsThrough N S K ⊆ S := by
  rintro x ⟨n,_,hn⟩
  exact ds_residual_antitone N S (Nat.zero_le n) hn.1

/-- The genuine finite-scale structural goal. It is separated from time
truncation and patching, so a proof of it does not need to construct any
global dynamics for a modified seed configuration. -/
structure DSFiniteScalePatchFamily {d : ℕ} (P : DSMultiscaleBlueprint d)
    (s : SeedField d) (K : ℕ) where
  Index : Type
  inner : Index → Set (Lattice d)
  outer : Index → Set (Lattice d)
  inner_subset_outer : ∀ i, inner i ⊆ outer i
  seeds_covered : dsSeedsThrough P.annulus (seedSet s) K ⊆ ⋃ i, inner i
  inner_certified : ∀ i, inner i ⊆ P.region s
  outer_guarded : ∀ i, outer i ⊆ P.guardRegion s
  shell : ∀ i x y, x ∈ inner i → ExternalAdjacent x y → y ∈ outer i
  separated : ∀ i j, i ≠ j → ∀ x ∈ outer j, ∀ y ∈ outer i, ¬ ExternalAdjacent x y
  local_capture : ∀ i (h : ExternalSSPInput d) T,
    DSRestrictedSSP P.kappa (dsSeedsThrough P.annulus (seedSet s) K ∩ outer i) (outer i) h T →
    dsBlueAt h T ∩ outer i ⊆ inner i

def DSFinitePatchesLeaf {d : ℕ} (P : DSMultiscaleBlueprint d) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) →
    ∀ K, Nonempty (DSFiniteScalePatchFamily P s K)

theorem ds_blueprint_capture_of_finite_patches {d : ℕ} (P : DSMultiscaleBlueprint d)
    (hf : DSFinitePatchesLeaf P) : DSBlueprintCapture P := by
  intro s hs hguard h ha x hx
  obtain ⟨⟨T,ht⟩,hb⟩ := hx
  obtain ⟨K,hK⟩ := ds_finitePrefix_seed_scale_bound ha P.annulus hs T
  obtain ⟨F⟩ := hf s hs K
  have horig : (0 : Lattice d) ∉ ⋃ i, F.outer i := by
    intro ho
    obtain ⟨i,hi⟩ := mem_iUnion.mp ho
    exact hguard (F.outer_guarded i hi)
  have hp := ds_patch_local_capture_prefix P.kappa _ _ F.inner F.outer F.inner_subset_outer
    F.seeds_covered horig F.shell F.separated F.local_capture h ha T
    (fun y t hle he => ⟨fun hy => hK y hy ⟨t,he,hle⟩,fun hy => ds_seedsThrough_subset _ _ _ hy⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hp ⟨hb,T,le_rfl,ht⟩)
  exact F.inner_certified i hi

#print axioms ds_blueprint_capture_of_finite_patches
end SIR
