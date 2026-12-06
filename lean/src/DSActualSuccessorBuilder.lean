import DSCertifiedPatches

noncomputable section
open Classical Set
namespace SIR

theorem ds_seedsThrough_succ {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (k : ℕ) :
    dsSeedsThrough N S (k+1) = dsSeedsThrough N S k ∪ dsLayer N S (k+1) := by
  ext x
  constructor
  · rintro ⟨j,hj,hx⟩
    by_cases h : j ≤ k
    · exact Or.inl ⟨j,h,hx⟩
    · have he : j = k+1 := by omega
      exact Or.inr (he ▸ hx)
  · rintro (⟨j,hj,hx⟩ | hx)
    · exact ⟨j,hj.trans (Nat.le_succ _),hx⟩
    · exact ⟨k+1,le_rfl,hx⟩

/-- Construct the real successor components. The only dynamic input is
local capture in a component containing a fresh cube, stated on that
actual derived domain with the precise union of old contained inner patches. -/
theorem ds_certified_successor_builder {d : ℕ} {J : Type*} {P : DSMultiscaleBlueprint d}
    {Q : ℕ} {b c : ℕ → ℕ} {s : SeedField d} {k : ℕ}
    (F : DSCertifiedAnnularPatches P Q b c s k)
    (X B : J → Set (Lattice d))
    (hXconn : ∀ j, ∀ x ∈ X j, ∀ y ∈ X j, ExternalConnectedIn (X j) x y)
    (hBX : ∀ j, B j ⊆ X j)
    (hBnb : ∀ j x y, x ∈ B j → ExternalAdjacent x y → y ∈ X j)
    (hFresh : dsLayer P.annulus (seedSet s) (k+1) ⊆ ⋃ j,B j)
    (hBpref : ∀ j, B j ⊆ dsMetricPrefix Q b s (k+2))
    (hBcert : ∀ j, B j ⊆ P.region s)
    (hXpref : ∀ j, X j ⊆ dsMetricPrefix Q c s (k+2))
    (hXcert : ∀ j, X j ⊆ P.guardRegion s)
    (hNew : let V := (⋃ i, F.patches.outer i) ∪ ⋃ j,X j
      ∀ j a, (∃ x ∈ X j, x ∈ dsNNComp V a) →
        ∀ (h : ExternalSSPInput d) T,
          DSRestrictedSSP P.kappa (dsSeedsThrough P.annulus (seedSet s) (k+1) ∩ dsNNComp V a)
            (dsNNComp V a) h T →
          dsBlueAt h T ∩ dsNNComp V a ⊆
            B j ∪ ⋃ i : {i // F.patches.outer i ⊆ dsNNComp V a}, F.patches.inner i.val) :
    Nonempty (DSCertifiedAnnularPatches P Q b c s (k+1)) := by
  let old := F.patches
  let V := (⋃ i, old.outer i) ∪ ⋃ j,X j
  let K := {C : Set (Lattice d) // ∃ a ∈ V, C = dsNNComp V a}
  let Cnew (D : K) := (⋃ j : {j // X j ⊆ D.val}, B j.val) ∪
    ⋃ i : {i // old.outer i ⊆ D.val}, old.inner i.val
  have hD (D : K) : D.val ⊆ V := by
    obtain ⟨a,_,he⟩ := D.property
    rw [he]
    exact ds_nnComp_subset _ _
  have hVpref : V ⊆ dsMetricPrefix Q c s (k+2) := by
    rintro x (hx | hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ds_metricPrefix_mono_time _ _ _ (Nat.le_succ _) (F.outer_prefix i hi)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hXpref j hj
  have hVguard : V ⊆ P.guardRegion s := by
    rintro x (hx | hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact old.outer_guarded i hi
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hXcert j hj
  refine ⟨⟨{
    Index := K
    inner := Cnew
    outer := Subtype.val
    inner_subset_outer := ?_
    seeds_covered := ?_
    inner_certified := ?_
    outer_guarded := fun D => (hD D).trans hVguard
    shell := ?_
    separated := ?_
    local_capture := ?_ }, ?_,fun D => (hD D).trans hVpref,?_⟩⟩
  · rintro D x (hx | hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact j.property (hBX j.val hj)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact i.property (old.inner_subset_outer i.val hi)
  · intro x hx
    rw [ds_seedsThrough_succ] at hx
    rcases hx with hx | hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (old.seeds_covered hx)
      have hxD := old.inner_subset_outer i hi
      have hsub : old.outer i ⊆ V := fun _ h => Or.inl (mem_iUnion.mpr ⟨i,h⟩)
      let D : K := ⟨dsNNComp V x,x,hsub hxD,rfl⟩
      have hOld : old.outer i ⊆ D.val :=
        ds_nnComp_transports_subset hsub (F.outer_connected i) hxD (.refl x (hsub hxD))
      exact mem_iUnion.mpr ⟨D,Or.inr (mem_iUnion.mpr ⟨⟨i,hOld⟩,hi⟩)⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (hFresh hx)
      have hxX := hBX j hj
      have hsub : X j ⊆ V := fun _ h => Or.inr (mem_iUnion.mpr ⟨j,h⟩)
      let D : K := ⟨dsNNComp V x,x,hsub hxX,rfl⟩
      have hNew : X j ⊆ D.val :=
        ds_nnComp_transports_subset hsub (hXconn j) hxX (.refl x (hsub hxX))
      exact mem_iUnion.mpr ⟨D,Or.inl (mem_iUnion.mpr ⟨⟨j,hNew⟩,hj⟩)⟩
  · rintro D x (hx | hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hBcert j.val hj
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact old.inner_certified i.val hi
  · rintro D x y (hx | hx) he
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact j.property (hBnb j.val x y hj he)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact i.property (old.shell i.val x y hi he)
  · intro D E hne x hx y hy he
    obtain ⟨a,_,ha⟩ := D.property
    obtain ⟨b,_,hb⟩ := E.property
    apply hne
    apply Subtype.ext
    change D.val = E.val
    rw [ha,hb]
    rw [ha] at hy
    rw [hb] at hx
    exact ds_nnComp_eq_of_adjacent hy hx (ds_adjacent_symm he)
  · intro D h T ha
    obtain ⟨a,haV,he⟩ := D.property
    by_cases hFound : ∃ j x, x ∈ X j ∧ x ∈ D.val
    · obtain ⟨j,x,hx,hxD⟩ := hFound
      have hsub : X j ⊆ V := fun _ h => Or.inr (mem_iUnion.mpr ⟨j,h⟩)
      have hNew' : X j ⊆ D.val := by
        rw [he] at hxD ⊢
        exact ds_nnComp_transports_subset hsub (hXconn j) hx hxD
      have hloc := hNew j a ⟨x,hx,he ▸ hxD⟩ h T (he ▸ ha)
      rintro y hy
      have hy' : y ∈ dsBlueAt h T ∩ dsNNComp V a := he ▸ hy
      rcases hloc hy' with h | h
      · exact Or.inl (mem_iUnion.mpr ⟨⟨j,hNew'⟩,h⟩)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        have hh : old.outer i.val ⊆ D.val := by rw [he]; exact i.property
        exact Or.inr (mem_iUnion.mpr ⟨⟨i.val,hh⟩,hi⟩)
    · have hNo (j) : Disjoint (dsNNComp V a) (X j) := by
        apply disjoint_left.mpr
        intro x hx hx'
        exact hFound ⟨j,x,hx',he.symm ▸ hx⟩
      obtain ⟨i,hi⟩ := ds_merged_component_without_new old.outer X F.outer_connected
        old.separated haV hNo
      have heq : D.val = old.outer i := he.trans hi
      have hh : old.outer i ⊆ D.val := by rw [heq]
      have ha' : DSRestrictedSSP P.kappa
          (dsSeedsThrough P.annulus (seedSet s) (k+1) ∩ old.outer i) (old.outer i) h T := heq ▸ ha
      have hp : DSRestrictedSSP P.kappa
          (dsSeedsThrough P.annulus (seedSet s) k ∩ old.outer i) (old.outer i) h T := by
        apply ds_restricted_seed_congr ha'
        intro y hy t ht hyt
        rw [ds_seedsThrough_succ]
        constructor
        · rintro ⟨hyS | hyF,_⟩
          · exact ⟨hyS,hy⟩
          · obtain ⟨j,hj⟩ := mem_iUnion.mp (hFresh hyF)
            exact (hFound ⟨j,y,hBX j hj,hh hy⟩).elim
        · exact fun h => ⟨Or.inl h.1,h.2⟩
      rintro y hy
      have hy' := old.local_capture i h T hp (heq ▸ hy)
      exact Or.inr (mem_iUnion.mpr ⟨⟨i,hh⟩,hy'⟩)
  · rintro D x (hx | hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hBpref j.val hj
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ds_metricPrefix_mono_time _ _ _ (Nat.le_succ _) (F.inner_prefix i.val hi)
  · intro D x hx y hy
    change x ∈ D.val at hx
    change y ∈ D.val at hy
    change ExternalConnectedIn D.val x y
    obtain ⟨a,_,he⟩ := D.property
    rw [he] at hx hy ⊢
    exact ds_nnComp_connected_in_self hx hy

#print axioms ds_certified_successor_builder
end SIR
