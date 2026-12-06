import DSChronologicalInlet
import DSFillNewWitness
import DSOutsideBox

noncomputable section
open Classical Set
namespace SIR

/-- First-scale local capture from three purely geometric facts: every
boundary inlet is outside the core; the gate catches a crossing; and the
gate has short red walks safely distant from every seed. No entrance time
or red start is assumed; they are recovered from the first actual seed. -/
theorem ds_oneScale_local_capture {d : ℕ} {κ : ℝ} {S M C G W : Set (Lattice d)}
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S M h T)
    (hS : S ∩ M ⊆ C) (hWM : W ⊆ M) (hGW : G ⊆ W)
    (hIn : Disjoint (dsInnerBoundary M) C)
    (hgate : ∀ x ∈ C, ∀ y ∈ M, ExternalAdjacent x y → y ∉ C → y ∈ G)
    (m l : ℕ)
    (hwalk : ∀ z ∈ G, ∀ y ∈ G, ∃ n ≤ m, DSRedWalk W z n y)
    (hsep : ∀ x ∈ S ∩ M, ∀ y ∈ W, l ≤ dsL1 x y)
    (hfast : (m:ℝ)*h.r < (l:ℝ)*h.ξ) :
    dsBlueAt h T ∩ M ⊆ C := by
  let A := {x | x ∈ S ∩ M ∧ x ∈ dsOccupiedAt h T}
  by_cases hA : A.Nonempty
  · have hF : A.Finite := (ha.finite_time T).subset
      (fun _ hx => ⟨hx.1.2,by
        obtain ⟨t,ht,he⟩ := hx.2
        exact ⟨t,he,ht⟩⟩)
    let f (x : Lattice d) : ℝ := (h.time x).getD 0
    let F := hF.toFinset.image f
    have hFn : F.Nonempty := by
      obtain ⟨x,hx⟩ := hA
      exact ⟨f x,Finset.mem_image_of_mem f (hF.mem_toFinset.mpr hx)⟩
    obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp (F.min'_mem hFn)
    obtain ⟨hxS,a,haT,hax⟩ : x ∈ S ∩ M ∧ x ∈ dsOccupiedAt h T := hF.mem_toFinset.mp hx
    have hmin (y) (hy : y ∈ S ∩ M) (t) (ht : h.time y = some t) : a ≤ t := by
      by_cases htT : t ≤ T
      · have hym : f y ∈ F := Finset.mem_image_of_mem f (hF.mem_toFinset.mpr ⟨hy,t,htT,ht⟩)
        have hle := F.min'_le (f y) hym
        rw [← hfx] at hle
        simpa [f,hax,ht] using hle
      · exact haT.trans (le_of_not_ge htT)
    obtain ⟨v,hv,hpath⟩ := ds_restricted_inlet_path ha hxS.2 haT hax
    have hvC : v ∈ Cᶜ := fun hv' => disjoint_left.mp hIn hv hv'
    have hstart (v y : Lattice d) (p : ExternalConnectedIn (M ∩ dsOccupiedAt h a) v y) :
        v ∈ M ∩ dsOccupiedAt h a := by
      induction p with
      | refl hv => exact hv
      | step _ _ _ ih => exact ih
    have hvO := hstart v x hpath
    let D := Cᶜ ∩ (M ∩ dsOccupiedAt h a)
    have hNo : ¬ ExternalConnectedIn D v x := by
      intro hh
      have hn : x ∈ D := by cases hh <;> assumption
      exact hn.1 (hS hxS)
    obtain ⟨z,w,hz,he,hw,hw'⟩ := ds_conn_first_exit (B := D) ⟨hvC,hvO⟩ hpath hNo
    have hzD : z ∈ D := by cases hz <;> assumption
    have hwC : w ∈ C := Classical.not_not.mp (fun hn => hw' ⟨hn,hw⟩)
    have hzG := hgate w hwC z hzD.2.1 (ds_adjacent_symm he) hzD.1
    obtain ⟨s,hs,hsz⟩ := hzD.2.2
    have hdelay := ds_restricted_one_scale_gate_delay ha hWM m l hmin hsep hfast
    have hwon := ds_restricted_gate_race ha hWM hGW z hsz hs m (hwalk z hzG) hdelay
    exact ds_restricted_containment_by_gate ha hS hgate hwon
  · rintro y ⟨⟨hyb,t,ht,he⟩,hy⟩
    obtain ⟨x,hx,u,hu,_,hxu,_⟩ := ds_restricted_blue_seed_delay ha hy ht he hyb
    exact (hA ⟨x,hx,u,hu.trans ht,hxu⟩).elim

#print axioms ds_oneScale_local_capture
end SIR
