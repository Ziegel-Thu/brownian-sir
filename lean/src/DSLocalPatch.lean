import DSRestrictedSSP

noncomputable section
open Classical Set
namespace SIR

/-- Finite-prefix patching: the analogue of the first-escape argument.
The local hypothesis is restricted to prefixes with no incoming blue;
boundary red arrival times and all same-time ties are arbitrary. -/
theorem ds_patch_local_capture {d : ℕ} {I : Type*} (κ : ℝ)
    (S : Set (Lattice d)) (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i)
    (hseed : S ⊆ ⋃ i, C i)
    (h0 : (0 : Lattice d) ∉ ⋃ i, D i)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hlocal : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    (h : ExternalSSPInput d) (ha : ExternalSSPAdmissible κ S h) :
    h.everBlue ⊆ ⋃ i, C i := by
  intro z hz
  by_contra hzc
  obtain ⟨⟨T,hT⟩,hb⟩ := hz
  have hbad : ¬ dsBlueAt h T ⊆ ⋃ i, C i := fun hc => hzc (hc ⟨hb,T,le_rfl,hT⟩)
  obtain ⟨x,t,hxc,hxb,hxt,_,hbefore⟩ := ds_first_blue_violation ha hbad
  have hCset : (⋃ i, C i) ⊆ ⋃ i, D i := iUnion_mono hCD
  have hslow : 0 < h.ξ := ha.2.1.trans ha.2.2.1
  have hBlueInD : dsBlueAt h t ⊆ ⋃ i, D i := by
    rintro y ⟨hyb,u,hu,huy⟩
    by_cases hys : y ∈ S
    · exact hCset (hseed hys)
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
  exact hxc (mem_iUnion.mpr ⟨i,hlocal i h t hR ⟨hxBlue,hi⟩⟩)

#print axioms ds_patch_local_capture
end SIR
