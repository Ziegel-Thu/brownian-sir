import DSFirstFreshRace

noncomputable section
open Classical Set
namespace SIR

theorem ds_old_patch_inside_macro_or_outside_gate {d : ℕ} {D G : Set (Lattice d)}
    (a : Lattice d) (R : ℕ) (hDG : D ⊆ G)
    (hD : ∀ x ∈ D, ∀ y ∈ D, ExternalConnectedIn D x y) :
    D ⊆ dsMacroObstacle a R G ∨
      Disjoint D (dsMacroObstacle a R G ∪ dsMacroGate a R G) := by
  let B := dsMacroObstacle a R G
  by_cases h : ∃ x ∈ D, x ∈ B
  · obtain ⟨x,hx,hxB⟩ := h
    left
    intro y hy
    exact ds_conn_trans hxB (ds_conn_mono (hDG.trans subset_union_right) (hD x hx y hy))
  · right
    apply disjoint_left.mpr
    rintro x hx (hxB | hxGate)
    · exact h ⟨x,hx,hxB⟩
    · have hn : x ∉ dsBoxRegion a R ∪ G := by
        obtain ⟨h0,z,hz,he⟩ := hxGate
        exact fun hx => h0 (ExternalConnectedIn.step hz he hx)
      exact hn (Or.inr (hDG hx))

/-- Once the actual macro gate wins, all blue outside the new component
is recaptured by the old full patches lying entirely outside it. -/
theorem ds_macro_race_final_capture {d : ℕ} {I : Type*} {κ : ℝ}
    (a : Lattice d) (R : ℕ)
    {S F M G : Set (Lattice d)} (C D : I → Set (Lattice d))
    (hCD : ∀ i, C i ⊆ D i) (hDM : ∀ i, D i ⊆ M) (hDG : ∀ i, D i ⊆ G)
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hS : S ∩ M ⊆ ⋃ i,C i) (hF : F ∩ M ⊆ dsMacroObstacle a R G)
    (hnb : ∀ i x y, x ∈ C i → ExternalAdjacent x y → y ∈ D i)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    (hOld : ∀ i (h : ExternalSSPInput d) T, DSRestrictedSSP κ (S ∩ D i) (D i) h T →
      dsBlueAt h T ∩ D i ⊆ C i)
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ (S ∪ F) M h T)
    (hSafe : Disjoint (dsMacroGate a R G) (dsBlueAt h T)) :
    dsBlueAt h T ∩ M ⊆ dsMacroObstacle a R G ∪ ⋃ i,C i := by
  let B := dsMacroObstacle a R G
  let H := dsMacroGate a R G
  let J := {i : I // Disjoint (D i) (B ∪ H)}
  have hgate : ∀ x ∈ B, ∀ y ∈ M, ExternalAdjacent x y → y ∉ B → y ∈ H :=
    fun x hx y _ he hy => ⟨hy,x,hx,he⟩
  have hD' (i : J) : D i.val ⊆ M \ (B ∪ H) :=
    fun _ hx => ⟨hDM _ hx,disjoint_left.mp i.property hx⟩
  have hseed : (S∪F) ∩ (M \ (B ∪ H)) ⊆ ⋃ i : J,C i.val := by
    rintro x ⟨hs | hf,hxM,hxBH⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hS ⟨hs,hxM⟩)
      rcases ds_old_patch_inside_macro_or_outside_gate a R (hDG i) (hconn i) with h | h
      · exact (hxBH (Or.inl (h (hCD i hi)))).elim
      · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
    · exact (hxBH (Or.inl (hF ⟨hf,hxM⟩))).elim
  have hLoc (i : J) (h : ExternalSSPInput d) T
      (ha : DSRestrictedSSP κ ((S∪F) ∩ D i.val) (D i.val) h T) :
      dsBlueAt h T ∩ D i.val ⊆ C i.val := by
    apply hOld i.val h T
    apply ds_restricted_seed_congr ha
    intro x hx t ht he
    constructor
    · rintro ⟨hs | hf,hx⟩
      · exact ⟨hs,hx⟩
      · exact ((hD' i hx).2 (Or.inl (hF ⟨hf,hDM _ hx⟩))).elim
    · exact fun h => ⟨Or.inl h.1,h.2⟩
  have hres := ds_capture_outside_closed_gate (fun i : J => C i.val) (fun i : J => D i.val)
    hgate (fun i => hCD i.val) hD' hseed
    (fun i => hnb i.val)
    (fun i j hne => hsep i.val j.val (fun hh => hne (Subtype.ext hh)))
    hLoc ha hSafe
  rintro x hx
  rcases hres hx with h | h
  · exact Or.inl h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)

#print axioms ds_macro_race_final_capture
end SIR
