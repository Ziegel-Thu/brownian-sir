import DSActualDomainMerge

noncomputable section
open Classical Set
namespace SIR

/-- The stronger induction invariant used by the actual successor domains.
The previous outer domains stay inside the paid-metric obstacle set at that
scale (and therefore inside its guard), and they are connected. -/
structure DSCertifiedAnnularPatches {d : ℕ} (P : DSMultiscaleBlueprint d)
    (Q : ℕ) (b c : ℕ → ℕ) (s : SeedField d) (k : ℕ) where
  patches : DSFiniteScalePatchFamily P s k
  inner_prefix : ∀ i, patches.inner i ⊆ dsMetricPrefix Q b s (k+1)
  outer_prefix : ∀ i, patches.outer i ⊆ dsMetricPrefix Q c s (k+1)
  outer_connected : ∀ i, ∀ x ∈ patches.outer i, ∀ y ∈ patches.outer i,
    ExternalConnectedIn (patches.outer i) x y

theorem ds_certified_annular_zero {d Q : ℕ} (hd : 2 ≤ d) (hQd : 8*d ≤ Q)
    (b c g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb0 : d ≤ b 0) (hc0 : 3*d ≤ c 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (s : SeedField d) :
    Nonempty (DSCertifiedAnnularPatches (dsAnnularBlueprint d Q b g hb hg κ hκ) Q b c s 0) := by
  obtain ⟨F,hF⟩ := ds_annular_zero_patch_cubes hd hQd b g hb hg hb0 hg0 κ hκ hκ' s
  refine ⟨⟨F,?_,?_,?_⟩⟩
  · intro i x hx
    obtain ⟨a,ha,hi,_⟩ := hF i
    rw [hi] at hx
    have h := ds_boxRegion_l1_le hx
    rw [ds_metricPrefix_succ_raw_cloud]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨a,ha,by change dsL1 a x ≤ b 0; omega⟩))
  · intro i x hx
    obtain ⟨a,ha,_,ho⟩ := hF i
    rw [ho] at hx
    have h := ds_boxRegion_l1_le hx
    rw [ds_metricPrefix_succ_raw_cloud]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨a,ha,by change dsL1 a x ≤ c 0; omega⟩))
  · intro i x hx y hy
    obtain ⟨a,_,_,ho⟩ := hF i
    rw [ho] at hx hy ⊢
    exact ds_conn_trans (ds_conn_reverse (ds_box_from_center_connected a 3 hx))
      (ds_box_from_center_connected a 3 hy)

def DSCertifiedSuccessorLeaf {d : ℕ} (P : DSMultiscaleBlueprint d)
    (Q : ℕ) (b c : ℕ → ℕ) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) → ∀ k,
    DSCertifiedAnnularPatches P Q b c s k → Nonempty (DSCertifiedAnnularPatches P Q b c s (k+1))

theorem ds_original_from_certified_step (d Q : ℕ) (hd : 2 ≤ d)
    (hQ : 24 ≤ Q) (hQd : 8*d ≤ Q)
    (b c g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hb8 : ∀ n, 8*b n ≤ dsQuadraticScales Q n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (hb0 : d ≤ b 0) (hc0 : 3*d ≤ c 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (hsucc : DSCertifiedSuccessorLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ) Q b c) :
    Nonempty (ExternalEncapsulation d) := by
  apply ds_original_from_annular_finite_patches d hd Q hQ hQd b g hb hg hb8 hg8 κ hκ
  intro s hs k
  have hn (k : ℕ) : Nonempty (DSCertifiedAnnularPatches
      (dsAnnularBlueprint d Q b g hb hg κ hκ) Q b c s k) := by
    induction k with
    | zero => exact ds_certified_annular_zero hd hQd b c g hb hg hb0 hc0 hg0 κ hκ hκ' s
    | succ k ih =>
      obtain ⟨F⟩ := ih
      exact hsucc s hs k F
  obtain ⟨F⟩ := hn k
  exact ⟨F.patches⟩

#print axioms ds_certified_annular_zero
#print axioms ds_original_from_certified_step
end SIR
