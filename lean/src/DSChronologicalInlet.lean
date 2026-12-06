import DSGateRace

noncomputable section
open Classical Set
namespace SIR

def dsOccupiedAt {d : ℕ} (h : ExternalSSPInput d) (t : ℝ) : Set (Lattice d) :=
  {x | ∃ u ≤ t, h.time x = some u}

theorem ds_occupiedAt_mono {d : ℕ} (h : ExternalSSPInput d) : Monotone (dsOccupiedAt h) := by
  rintro a b hab x ⟨u,hu,he⟩
  exact ⟨u,hu.trans hab,he⟩

/-- An occupied vertex admits an actual nearest-neighbor path to a boundary
inlet, with every vertex on the path already occupied by its arrival time.
Strictly earlier arrivals decrease the finite horizon rank; simultaneous
arrivals descend in the supplied causal relation. -/
theorem ds_restricted_inlet_path {d : ℕ} {κ : ℝ} {S M : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    {y : Lattice d} {t : ℝ} (hy : y ∈ M) (ht : t ≤ T) (hyt : h.time y = some t) :
    ∃ z ∈ dsInnerBoundary M, ExternalConnectedIn (M ∩ dsOccupiedAt h t) z y := by
  let F := (ha.finite_time T).toFinset
  let rankSet (t : ℝ) := F.filter (fun x => ∃ u < t, h.time x = some u)
  let rank (t : ℝ) := (rankSet t).card
  have hrank (x : Lattice d) (u t : ℝ) (hx : x ∈ M) (hu : u < t) (ht : t ≤ T)
      (hxu : h.time x = some u) : rank u < rank t := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro z hz
      obtain ⟨hzF,w,hw,he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzF,w,hw.trans hu,he⟩
    · intro he
      have hxF : x ∈ F := (ha.finite_time T).mem_toFinset.mpr ⟨hx,u,hxu,hu.le.trans ht⟩
      have hx' : x ∈ rankSet t := Finset.mem_filter.mpr ⟨hxF,u,hu,hxu⟩
      have hx'' : x ∈ rankSet u := he.symm ▸ hx'
      obtain ⟨_,w,hw,he⟩ := Finset.mem_filter.mp hx''
      exact hw.ne (Option.some.inj (he.symm.trans hxu))
  have go (n : ℕ) : ∀ (y : Lattice d) (t : ℝ), y ∈ M → t ≤ T →
      h.time y = some t → rank t = n →
      ∃ z ∈ dsInnerBoundary M, ExternalConnectedIn (M ∩ dsOccupiedAt h t) z y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y
      refine ha.causal_wf.induction (C := fun y => ∀ t : ℝ, y ∈ M → t ≤ T →
        h.time y = some t → rank t = n →
        ∃ z ∈ dsInnerBoundary M, ExternalConnectedIn (M ∩ dsOccupiedAt h t) z y) y ?_
      intro y ih'
      intro t hy ht hyt hr
      have hyO : y ∈ M ∩ dsOccupiedAt h t := ⟨hy,t,le_rfl,hyt⟩
      rcases ha.predecessor y hy t ht hyt with hyb | ⟨x,hx,he,u,hxu,hEq⟩
      · exact ⟨y,hyb,.refl y hyO⟩
      · have hArr : h.arrives x y t := ⟨he,u,hxu,hEq⟩
        have hnon : 0 ≤ h.delay x y := by
          have hcl := ha.clocks x y he
          rw [ExternalSSPInput.delay]
          split
          · exact hcl.2.2.1
          · exact hcl.1
        have hut : u ≤ t := by linarith
        by_cases heq : u = t
        · subst u
          have hc := ha.simultaneous x hx y hy t ht hyt hxu hArr
          obtain ⟨z,hz,hp⟩ := ih' x hc t hx ht hxu hr
          exact ⟨z,hz,.step hp he hyO⟩
        · have hlt := lt_of_le_of_ne hut heq
          have hnr : rank u < n := hr ▸ hrank x u t hx hlt ht hxu
          obtain ⟨z,hz,hp⟩ := ih (rank u) hnr x u hx (hut.trans ht) hxu rfl
          have hp' := ds_conn_mono (inter_subset_inter_right M (ds_occupiedAt_mono h hut)) hp
          exact ⟨z,hz,.step hp' he hyO⟩
  exact go (rank t) y t hy ht hyt rfl

#print axioms ds_restricted_inlet_path
end SIR
