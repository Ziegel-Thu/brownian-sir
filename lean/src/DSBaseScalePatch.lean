import DSOriginalFromFinitePatches
import DSCubeSeedCapture

noncomputable section
open Classical Set
namespace SIR

theorem ds_seedsThrough_zero {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) : dsSeedsThrough N S 0 = dsLayer N S 0 := by
  ext x
  constructor
  · rintro ⟨n,hn,hx⟩
    rwa [Nat.le_zero.mp hn] at hx
  · intro hx
    exact ⟨0,le_rfl,hx⟩

/-- The first actual carved layer admits the exact finite-stage patch family.
Later scales require the detour estimate through older shields. -/
theorem ds_annular_zero_patch_cubes {d Q : ℕ} (hd : 2 ≤ d) (hQd : 8*d ≤ Q)
    (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb0 : d ≤ b 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (s : SeedField d) :
    ∃ F : DSFiniteScalePatchFamily (dsAnnularBlueprint d Q b g hb hg κ hκ) s 0,
      ∀ i, ∃ a ∈ dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) 0,
        F.inner i = dsBoxRegion a 1 ∧ F.outer i = dsBoxRegion a 3 := by
  let u := dsQuadraticScales Q
  let L := dsLayer (dsLatticeAnnuli u) (seedSet s) 0
  let P := dsAnnularBlueprint d Q b g hb hg κ hκ
  have hsep (a z : L) (hne : a ≠ z) : Q < dsL1 a.val z.val := by
    have hi := ds_layer_gap u (seedSet s) 0 a.property z.property
    rcases hi with hi | hi
    · simp only [dsRadiusBudget,mul_zero] at hi
      have hzero := Nat.le_zero.mp hi
      apply False.elim
      apply hne
      apply Subtype.ext
      ext i
      have hcoord : (a.val i-z.val i).natAbs ≤ dsL1 a.val z.val :=
        Finset.single_le_sum (f := fun j => (a.val j - z.val j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · simpa [u,dsQuadraticScales] using hi
  have hbox (a : Lattice d) (k : ℕ) (x : Lattice d) (hx : x ∈ dsBoxRegion a k) :
      dsL1 a x ≤ d*k := by
    rw [ds_boxRegion_eq] at hx
    exact ds_l1_le_of_in_box hx
  refine ⟨{
    Index := L
    inner := fun a => dsBoxRegion a.val 1
    outer := fun a => dsBoxRegion a.val 3
    inner_subset_outer := fun a => ds_boxRegion_mono a.val (by decide)
    seeds_covered := ?_
    inner_certified := ?_
    outer_guarded := ?_
    shell := ?_
    separated := ?_
    local_capture := ?_ }, ?_⟩
  · intro x hx
    have hL : x ∈ L := by
      change x ∈ dsSeedsThrough (dsLatticeAnnuli u) (seedSet s) 0 at hx
      rwa [ds_seedsThrough_zero] at hx
    refine mem_iUnion.mpr ⟨⟨x,hL⟩,?_⟩
    intro i
    change x i - (1:ℤ) ≤ x i ∧ x i ≤ x i + 1
    omega
  · intro a x hx
    have hh : dsL1 a.val x ≤ b 0 := (hbox _ _ _ hx).trans (by simpa using hb0)
    exact Or.inl ⟨0,a.val,a.property,hh⟩
  · intro a x hx
    have hh : dsL1 a.val x ≤ g 0 := (hbox _ _ _ hx).trans (by simpa [Nat.mul_comm] using hg0)
    exact Or.inl ⟨0,a.val,a.property,hh⟩
  · intro a x y hx he
    exact ds_boxRegion_mono a.val (show 1+1 ≤ 3 by decide) (ds_box_exit a.val 1 hx he)
  · intro a z hne x hx y hy he
    have ht := hsep a z hne
    have h₁ := hbox z.val 3 x hx
    have h₂ := hbox a.val 3 y hy
    have h₃ := ds_l1_triangle a.val y z.val
    have h₄ := ds_l1_triangle y x z.val
    rw [ds_l1_comm y x,ds_adjacent_l1 he,ds_l1_comm x z.val] at h₄
    omega
  · intro a h T ha
    have hseed : (dsSeedsThrough P.annulus (seedSet s) 0 ∩ dsBoxRegion a.val 3) ∩
        dsBoxRegion a.val 3 ⊆ {a.val} := by
      rintro x ⟨⟨hxs,hx⟩,_⟩
      have hL : x ∈ L := by
        change x ∈ dsSeedsThrough (dsLatticeAnnuli u) (seedSet s) 0 at hxs
        rwa [ds_seedsThrough_zero] at hxs
      by_contra hne
      have hh : a ≠ (⟨x,hL⟩ : L) := fun hh => hne (congrArg Subtype.val hh.symm)
      have hs := hsep a ⟨x,hL⟩ hh
      change Q < dsL1 a.val x at hs
      have := hbox a.val 3 x hx
      omega
    exact ds_cube_center_capture hd hκ' a.val 1 2 rfl hseed ha

  · intro i
    exact ⟨i.val,i.property,rfl,rfl⟩

theorem ds_annular_zero_patch {d Q : ℕ} (hd : 2 ≤ d) (hQd : 8*d ≤ Q)
    (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb0 : d ≤ b 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (s : SeedField d) :
    Nonempty (DSFiniteScalePatchFamily (dsAnnularBlueprint d Q b g hb hg κ hκ) s 0) := by
  obtain ⟨F,_⟩ := ds_annular_zero_patch_cubes hd hQd b g hb hg hb0 hg0 κ hκ hκ' s
  exact ⟨F⟩

#print axioms ds_annular_zero_patch
end SIR
