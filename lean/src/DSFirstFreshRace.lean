import DSFreshMacroRace

noncomputable section
open Classical Set
namespace SIR

/-- Dynamic successor race inside a fixed macro-domain, with old patches
and a fresh central cluster. Geometry appears only through the gate walk
and the paid-distance bound; the first fresh seed and its red gate entry
are recovered from the actual trajectory. -/
theorem ds_first_fresh_race_gate_safe {d : ℕ} {I : Type*} {κ : ℝ}
    {S F M B U W : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M)
    (hS : S ∩ M ⊆ ⋃ i,C i) (hF : F ∩ M ⊆ U ∩ B)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hOld : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    (hFhit : ∀ i, (∃ x ∈ D i, x ∈ F) → D i ⊆ U)
    (hWM : W ⊆ M) (hGate : dsOuterBoundary B ⊆ W)
    (hWC : Disjoint W (⋃ i,C i)) (hIn : Disjoint (dsInnerBoundary M) B)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ (S ∪ F) M h T)
    (m l : ℕ)
    (hwalk : ∀ z ∈ dsOuterBoundary B, ∀ y ∈ dsOuterBoundary B, ∃ k ≤ m, DSRedWalk W z k y)
    (hgeo : ∀ x ∈ U ∩ M, ∀ y ∈ W, ∀ n, DSCostWalk (⋃ i,D i) x n y → l ≤ n)
    (hfast : (m:ℝ)*h.r < (l:ℝ)*h.ξ) :
    Disjoint (dsOuterBoundary B) (dsBlueAt h T) := by
  let F0 := (F ∩ M) ∩ dsOccupiedAt h T
  by_cases hF0 : F0.Nonempty
  · have hfin : F0.Finite := (ha.finite_time T).subset (fun x hx => by
      obtain ⟨t,ht,he⟩ := hx.2
      exact ⟨hx.1.2,t,he,ht⟩)
    let f (x : Lattice d) := (h.time x).getD 0
    let L := hfin.toFinset.image f
    have hLn : L.Nonempty := by
      obtain ⟨x,hx⟩ := hF0
      exact ⟨f x,Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hx)⟩
    obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp (L.min'_mem hLn)
    have hx' := hfin.mem_toFinset.mp hx
    obtain ⟨A,hAT,hxA⟩ := hx'.2
    have hmin (y : Lattice d) (hyM : y ∈ M) (t : ℝ) (he : h.time y = some t) (hy : y ∈ F) : A ≤ t := by
      by_cases ht : t ≤ T
      · have hym : f y ∈ L := Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr ⟨⟨hy,hyM⟩,t,ht,he⟩)
        have hle := L.min'_le (f y) hym
        rw [← hfx] at hle
        simpa [f,hxA,he] using hle
      · exact hAT.trans (le_of_not_ge ht)
    have hOldEarly := ds_nested_old_capture_before_first_fresh_seed C D
      hCD hDM hS hnb hsep hOld ha hmin
    obtain ⟨z,hz,u,hu,hzu⟩ := ds_macro_gate_entry_before_seed ha hIn hx'.1.2 (hF hx'.1).2 hxA hAT
    have hseed : (S∪F) ∩ M ⊆ U ∪ ⋃ i,C i := by
      rintro v ⟨hS' | hF',hM⟩
      · exact Or.inr (hS ⟨hS',hM⟩)
      · exact Or.inl (hF ⟨hF',hM⟩).1
    have hOld' (i) (hNi : ¬ D i ⊆ U) (h' : ExternalSSPInput d) t
        (hP : DSRestrictedSSP κ ((S ∪ F) ∩ D i) (D i) h' t) :
        dsBlueAt h' t ∩ D i ⊆ C i := by
      apply hOld i h' t
      apply ds_restricted_seed_congr hP
      intro y hy u hu he
      constructor
      · rintro ⟨hS' | hF',hy⟩
        · exact ⟨hS',hy⟩
        · exact (hNi (hFhit i ⟨y,hy,hF'⟩)).elim
      · exact fun h => ⟨Or.inl h.1,h.2⟩
    have hdelay := ds_restricted_weighted_gate_delay C D hCD hDM hseed hnb hsep hconn hOld'
      ha hWM hWC
      (fun x hx t ht hb he => hOldEarly x hx t (ht.le.trans hAT) ht hb he)
      m l hgeo hfast
    exact ds_restricted_gate_race ha hWM hGate z hzu hu m (hwalk z hz) hdelay
  · have hNo : DSRestrictedSSP κ S M h T := by
      apply ds_restricted_seed_congr ha
      intro y hy t ht he
      constructor
      · rintro (hs | hf)
        · exact hs
        · exact (hF0 ⟨y,⟨hf,hy⟩,t,ht,he⟩).elim
      · exact Or.inl
    have hOld0 := ds_nested_local_patch C D hCD hDM hS hnb hsep hOld hNo
    exact disjoint_left.mpr fun y hy hb => disjoint_left.mp hWC (hGate hy)
      (hOld0 ⟨hb,hWM (hGate hy)⟩)

#print axioms ds_first_fresh_race_gate_safe
end SIR
