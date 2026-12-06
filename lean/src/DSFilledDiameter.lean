import DSFillBoxBound

noncomputable section
open Classical Set
namespace SIR

/-- A uniform bound on raw star-components gives a uniform bound on
ordinary components after filling all finite holes. -/
theorem ds_filled_diameter_of_raw_star_diameter {d : ℕ} (hd : 2 ≤ d)
    (C : Set (Lattice d)) (R : ℕ)
    (hR : ∀ a b, DSPathIn DSStarAdjacent C a b → dsL1 a b ≤ R)
    {x y : Lattice d} (hxy : ExternalConnectedIn (dsFill C) x y) :
    dsL1 x y ≤ 2 * (d * R) := by
  let H (a : Lattice d) := dsFill (dsStarComp C a)
  have hbox (a) : H a ⊆ ↑(dsLatticeBox R a) :=
    ds_fill_preserves_box a R (fun z hz => ds_l1_mem_box R a z (hR a z hz))
  have hfin (a) : (H a).Finite := (dsLatticeBox R a).finite_toSet.subset (hbox a)
  have hdiam (a x y) (hx : x ∈ H a) (hy : y ∈ H a) : dsL1 x y ≤ 2 * (d * R) := by
    have h₁ := ds_l1_le_of_in_box (hbox a hx)
    have h₂ := ds_l1_le_of_in_box (hbox a hy)
    rw [ds_l1_comm a x] at h₁
    have h₃ := ds_l1_triangle x a y
    omega
  let B : Set (Lattice d) := ↑(dsLatticeBox (2*(d*R)) x)
  have hfB : B.Finite := (dsLatticeBox _ x).finite_toSet
  have hcard (a) (hx : x ∈ H a) : (H a).ncard ≤ B.ncard :=
    Set.ncard_le_ncard (fun z hz => ds_l1_mem_box _ _ _ (hdiam a x z hx hz)) hfB
  have hx : x ∈ dsFill C := by induction hxy with
    | refl hx => exact hx
    | step _ _ _ ih => exact ih
  obtain ⟨a,ha,hax⟩ := ds_fill_star_cover hd C x hx
  let P (n : ℕ) := ∃ a ∈ C, x ∈ H a ∧ (H a).ncard = n
  have hP : P ((H a).ncard) := ⟨a,ha,hax,rfl⟩
  let m := Nat.findGreatest P B.ncard
  have hm : P m := Nat.findGreatest_spec (hcard a hax) hP
  obtain ⟨b,hb,hxb,hcb⟩ := hm
  have hmax (a) (ha : a ∈ C) (hba : H b ⊆ H a) : H a ⊆ H b := by
    have hxa : x ∈ H a := hba hxb
    have hle : (H a).ncard ≤ m :=
      Nat.le_findGreatest (hcard a hxa) (P := P) ⟨a,ha,hxa,rfl⟩
    by_contra hn
    exact (not_lt_of_ge (hcb ▸ hle))
      (Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr ⟨hba,hn⟩) (hfin a))
  have hcl (z w) (hz : z ∈ H b) (he : ExternalAdjacent z w)
      (hw : w ∈ dsFill C) : w ∈ H b := by
    obtain ⟨a,ha,hwa⟩ := ds_fill_star_cover hd C w hw
    rcases ds_star_hull_touching hd hz hwa (Or.inr he) with h | h
    · exact hmax a ha h hwa
    · exact h hwa
  have hy : y ∈ H b := by
    induction hxy with
    | refl _ => exact hxb
    | step _ he hw ih => exact hcl _ _ ih he hw
  exact hdiam b x y hxb hy

#print axioms ds_filled_diameter_of_raw_star_diameter
end SIR
