import DSMultiscaleAssembly

noncomputable section
open Classical Set
namespace SIR

theorem ds_blue_has_slow_parent {d : ℕ} {κ : ℝ} {S : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h)
    {y : Lattice d} {t : ℝ} (ht : h.time y = some t) (hb : h.blue y) (hn : y ∉ S) :
    ∃ x u, ExternalAdjacent x y ∧ h.blue x ∧ h.time x = some u ∧
      0 ≤ u ∧ t = u + h.ξ := by
  obtain ⟨_,hr,hξ,_,_,hnonneg,_,horigin,_,_,hblue,_,_,_⟩ := ha
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn (horigin.mp hb)
  obtain ⟨x,harr,hp⟩ := ((hblue y t hy ht).mp hb).resolve_left hn
  obtain ⟨hxy,u,hu,he⟩ := harr
  refine ⟨x,u,hxy,hp.1,hu,hnonneg _ _ hu,?_⟩
  simpa [ExternalSSPInput.delay,hp.1,hp.2] using he

/-- There is no spontaneous blue ancestry, including for admissible zero
clocks: a non-seed blue birth specifically uses the strictly positive slow
clock ξ, so tracing blue ancestry terminates at an actual occupied seed. -/
theorem ds_blue_seed_ancestry {d : ℕ} {κ : ℝ} {S : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h)
    {y : Lattice d} (hy : y ∈ h.everBlue) :
    ∃ x ∈ S, ExternalConnectedIn h.everBlue x y := by
  have hξ : 0 < h.ξ := ha.2.1.trans ha.2.2.1
  have help (n : ℕ) (y : Lattice d) (t : ℝ) (ht : h.time y = some t) (hb : h.blue y)
      (hn : t < (n : ℝ) * h.ξ) : ∃ x ∈ S, ExternalConnectedIn h.everBlue x y := by
    induction n generalizing y t with
    | zero =>
      have hnonneg := ha.2.2.2.2.2.1 y t ht
      norm_num at hn
      exact (not_lt_of_ge hnonneg hn).elim
    | succ n ih =>
      by_cases hs : y ∈ S
      · exact ⟨y,hs,.refl y ⟨⟨t,ht⟩,hb⟩⟩
      · obtain ⟨x,u,hxy,hBx,hu,_,hTu⟩ := ds_blue_has_slow_parent ha ht hb hs
        rw [Nat.cast_succ,hTu,add_mul,one_mul] at hn
        obtain ⟨z,hz,hpath⟩ := ih x u hu hBx ((add_lt_add_iff_right h.ξ).mp hn)
        exact ⟨z,hz,.step hpath hxy ⟨⟨t,ht⟩,hb⟩⟩
  obtain ⟨⟨t,ht⟩,hb⟩ := hy
  obtain ⟨n,hn⟩ := exists_nat_gt (t / h.ξ)
  exact help n y t ht hb ((div_lt_iff₀ hξ).mp hn)

theorem ds_seedless_has_no_blue {d : ℕ} {κ : ℝ} {h : ExternalSSPInput d}
    (ha : ExternalSSPAdmissible κ ∅ h) : h.everBlue = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨x,hx,_⟩ := ds_blue_seed_ancestry ha hy
  exact hx

#print axioms ds_blue_seed_ancestry
#print axioms ds_seedless_has_no_blue
end SIR
