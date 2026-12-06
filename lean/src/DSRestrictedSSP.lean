import DSSSPFinitePrefix

noncomputable section
open Classical Set
namespace SIR

def dsBlueAt {d : ℕ} (h : ExternalSSPInput d) (T : ℝ) : Set (Lattice d) :=
  {x | h.blue x ∧ ∃ t ≤ T, h.time x = some t}

def dsInnerBoundary {d : ℕ} (M : Set (Lattice d)) : Set (Lattice d) :=
  {y ∈ M | ∃ x ∉ M, ExternalAdjacent x y}

/-- Finite-horizon local process with arbitrary red entry through its boundary.
Interior arrivals are exactly the original first-arrival rules. A boundary
inlet may be forced from outside, but on the horizon it cannot inject blue.
No assumptions about its post-cutoff continuation are made. -/
structure DSRestrictedSSP {d : ℕ} (κ : ℝ) (S M : Set (Lattice d))
    (h : ExternalSSPInput d) (T : ℝ) : Prop where
  red_clock_pos : 0 < h.r
  blue_clock_slow : h.r < h.ξ
  ratio : κ = h.ξ / h.r
  clocks : ∀ x y, ExternalAdjacent x y →
    0 ≤ h.R x y ∧ h.R x y ≤ h.r ∧ 0 ≤ h.B x y ∧ h.B x y ≤ h.ξ
  time_nonneg : ∀ x t, h.time x = some t → 0 ≤ t
  first_arrival : ∀ x ∈ M, ∀ y ∈ M, ∀ t ≤ T, h.arrives x y t →
    ∃ u, h.time y = some u ∧ u ≤ t
  predecessor : ∀ y ∈ M, ∀ t ≤ T, h.time y = some t →
    y ∈ dsInnerBoundary M ∨ ∃ x ∈ M, h.arrives x y t
  blue_rule : ∀ y ∈ M, ∀ t ≤ T, h.time y = some t →
    (h.blue y ↔ y ∈ S ∨ ∃ x ∈ M, h.arrives x y t ∧ h.blueProposal x y)
  causal_wf : WellFounded h.causal
  simultaneous : ∀ x ∈ M, ∀ y ∈ M, ∀ t ≤ T, h.time y = some t → h.time x = some t →
    h.arrives x y t → h.causal x y
  finite_time : ∀ R : ℝ, {x | x ∈ M ∧ ∃ t, h.time x = some t ∧ t ≤ R}.Finite

theorem ds_restrict_without_blue_inlet {d : ℕ} {κ : ℝ} {S M : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h) (T : ℝ)
    (horig : (0 : Lattice d) ∉ M)
    (hin : ∀ x ∉ M, ∀ y ∈ M, ExternalAdjacent x y → x ∉ dsBlueAt h T) :
    DSRestrictedSSP κ (S ∩ M) M h T := by
  rcases ha with ⟨_,hr,hξ,hκ,hclock,htime,_,_,harr,hpred,hblue,hwf,hcausal,hfinite⟩
  refine ⟨hr,hξ,hκ,hclock,htime,?_,?_,?_,hwf,?_,?_⟩
  · intro x _ y _ t _ ht
    exact harr x y t ht
  · intro y hy t ht hyt
    have hn : y ≠ 0 := fun he => horig (he ▸ hy)
    obtain ⟨x,hxa⟩ := hpred y t hn hyt
    by_cases hx : x ∈ M
    · exact Or.inr ⟨x,hx,hxa⟩
    · exact Or.inl ⟨hy,x,hx,hxa.1⟩
  · intro y hy t ht hyt
    have hn : y ≠ 0 := fun he => horig (he ▸ hy)
    rw [hblue y t hn hyt]
    constructor
    · rintro (hseed | ⟨x,hxa,hxb⟩)
      · exact Or.inl ⟨hseed,hy⟩
      · have hx : x ∈ M := by
          by_contra hxo
          apply hin x hxo y hy hxa.1
          obtain ⟨u,hu,he⟩ := hxa.2
          refine ⟨hxb.1,u,?_,hu⟩
          have hd : h.delay x y = h.ξ := by
            simp [ExternalSSPInput.delay,hxb.1,hxb.2]
          rw [hd] at he
          linarith
        exact Or.inr ⟨x,hx,hxa,hxb⟩
    · rintro (⟨hs,_⟩ | ⟨x,_,hxa,hxb⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨x,hxa,hxb⟩
  · intro x _ y hy t _ hyt hxt hxy
    exact hcausal x y t (fun he => horig (he ▸ hy)) hyt hxt hxy
  · intro R
    exact (hfinite R).subset fun _ hx => hx.2

theorem ds_first_blue_violation {d : ℕ} {κ : ℝ} {S C : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h)
    {T : ℝ} (hb : ¬ dsBlueAt h T ⊆ C) :
    ∃ x t, x ∉ C ∧ h.blue x ∧ h.time x = some t ∧ t ≤ T ∧
      ∀ y u, h.blue y → h.time y = some u → u < t → y ∈ C := by
  let V := dsBlueAt h T ∩ Cᶜ
  have hv : V.Nonempty := by
    by_contra hn
    apply hb
    intro y hy
    by_contra hyc
    exact hn ⟨y,hy,hyc⟩
  have hF : V.Finite := by
    rcases ha with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hf⟩
    exact (hf T).subset (fun _ hv => by
      obtain ⟨t,ht,he⟩ := hv.1.2
      exact ⟨t,he,ht⟩)
  let f (x : Lattice d) : ℝ := (h.time x).getD 0
  let U := hF.toFinset.image f
  have hU : U.Nonempty := by
    obtain ⟨y,hy⟩ := hv
    exact ⟨f y,Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hy)⟩
  obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp (U.min'_mem hU)
  have hxV : x ∈ V := hF.mem_toFinset.mp hx
  obtain ⟨b,t,ht,he⟩ : h.blue x ∧ ∃ t ≤ T, h.time x = some t := hxV.1
  refine ⟨x,t,hxV.2,b,he,ht,?_⟩
  intro y u hy heu hlt
  by_contra hC
  have hyV : y ∈ V := ⟨⟨hy,u,hlt.le.trans ht,heu⟩,hC⟩
  have hle := U.min'_le (f y) (Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hyV))
  rw [← hfx] at hle
  have hf (w : Lattice d) (s : ℝ) (hw : h.time w = some s) : f w = s := by simp [f,hw]
  rw [hf _ _ he,hf _ _ heu] at hle
  exact (not_le_of_gt hlt) hle

#print axioms ds_restrict_without_blue_inlet
#print axioms ds_first_blue_violation
end SIR
