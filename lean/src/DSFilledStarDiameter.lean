import DSFilledCloudContainers

noncomputable section
open Classical Set
namespace SIR

theorem ds_interval_star {d : ℕ} {x y u v : Lattice d} (hxy : DSStarAdjacent x y)
    (hu : u ∈ dsCoordinateInterval x y) (hv : v ∈ dsCoordinateInterval x y) :
    DSStarAdjacent u v := by
  intro i
  have ha := hxy i
  have hb := hu i
  have hc := hv i
  change (u i-v i).natAbs ≤ 1
  change (x i-y i).natAbs ≤ 1 at ha
  omega

theorem ds_redWalk_connected {d : ℕ} {W : Set (Lattice d)} {x y : Lattice d} {m : ℕ}
    (p : DSRedWalk W x m y) : ExternalConnectedIn W x y := by
  induction p with
  | refl hx => exact .refl x hx
  | step _ he hz ih => exact .step ih he hz

theorem ds_star_hulls_touch_at_star {d : ℕ} (hd : 2 ≤ d) {C : Set (Lattice d)}
    {a b x y : Lattice d} (hx : x ∈ dsFill (dsStarComp C a)) (hy : y ∈ dsFill (dsStarComp C b))
    (he : DSStarAdjacent x y) :
    dsFill (dsStarComp C a) ⊆ dsFill (dsStarComp C b) ∨
      dsFill (dsStarComp C b) ⊆ dsFill (dsStarComp C a) := by
  by_cases h : dsStarComp C a = dsStarComp C b
  · rw [h]
    exact Or.inl Subset.rfl
  by_cases hx' : x ∈ dsFill (dsStarComp C b)
  · exact ds_star_hull_touching hd hx hx' (Or.inl rfl)
  by_cases hy' : y ∈ dsFill (dsStarComp C a)
  · exact ds_star_hull_touching hd hy' hy (Or.inl rfl)
  let W := dsCoordinateInterval x y
  have hp : ExternalConnectedIn W x y := ds_redWalk_connected (ds_rectangular_walk x y)
  have hexit (U : Set (Lattice d)) (v w : Lattice d) (p : ExternalConnectedIn W v w)
      (hv : v ∈ dsFill U) (hw : w ∉ dsFill U) : ∃ a ∈ W, a ∈ U := by
    have hstart (v w : Lattice d) (p : ExternalConnectedIn W v w) : v ∈ W := by
      induction p with
      | refl h => exact h
      | step _ _ _ ih => exact ih
    have hvW := hstart v w p
    have hNo : ¬ ExternalConnectedIn (W ∩ dsFill U) v w := by
      intro h
      have h' : w ∈ W ∩ dsFill U := by cases h <;> assumption
      exact hw h'.2
    obtain ⟨a,b,ha,he,hb,hb'⟩ := ds_conn_first_exit (B := W ∩ dsFill U) ⟨hvW,hv⟩ p hNo
    have hA : a ∈ W ∩ dsFill U := by cases ha <;> assumption
    exact ⟨a,hA.1,ds_fill_inner_boundary hA.2 (fun h => hb' ⟨hb,h⟩) he⟩
  obtain ⟨u,hu,hua⟩ := hexit _ x y hp hx hy'
  obtain ⟨v,hv,hvb⟩ := hexit _ y x (ds_conn_reverse hp) hy hx'
  exact (ds_star_comp_separated h hua hvb (ds_interval_star he hu hv)).elim

/-- A uniform bound on raw star-components gives a uniform bound on
star components after filling all finite holes. -/
theorem ds_filled_star_diameter_of_raw_star_diameter {d : ℕ} (hd : 2 ≤ d)
    (C : Set (Lattice d)) (R : ℕ)
    (hR : ∀ a b, DSPathIn DSStarAdjacent C a b → dsL1 a b ≤ R)
    {x y : Lattice d} (hxy : DSPathIn DSStarAdjacent (dsFill C) x y) :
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
  have hcl (z w) (hz : z ∈ H b) (he : DSStarAdjacent z w)
      (hw : w ∈ dsFill C) : w ∈ H b := by
    obtain ⟨a,ha,hwa⟩ := ds_fill_star_cover hd C w hw
    rcases ds_star_hulls_touch_at_star hd hz hwa he with h | h
    · exact hmax a ha h hwa
    · exact h hwa
  have hy : y ∈ H b := by
    induction hxy with
    | refl _ => exact hxb
    | step _ he hw ih => exact hcl _ _ ih he hw
  exact hdiam b x y hxb hy

#print axioms ds_star_hulls_touch_at_star
#print axioms ds_filled_star_diameter_of_raw_star_diameter
end SIR
