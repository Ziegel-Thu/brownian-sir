import DSMetricAssembly

noncomputable section
open Classical Set
namespace SIR

def dsMetricPrefix {d : ℕ} (Q : ℕ) (r : ℕ → ℕ) (s : SeedField d) (n : ℕ) :
    Set (Lattice d) := dsFill (dsRawPrefix (dsQuadraticScales Q) r (seedSet s) n)

theorem ds_metricPrefix_mono_time {d : ℕ} (Q : ℕ) (r : ℕ → ℕ) (s : SeedField d) :
    Monotone (dsMetricPrefix Q r s) := by
  intro n m h
  exact ds_fill_mono (ds_engulfBefore_mono _ _ _ h)

theorem ds_metricPrefix_mono_radius {d : ℕ} (Q : ℕ) {r g : ℕ → ℕ}
    (h : ∀ n, r n ≤ g n) (s : SeedField d) (n : ℕ) :
    dsMetricPrefix Q r s n ⊆ dsMetricPrefix Q g s n := by
  apply ds_fill_mono
  rintro x ⟨k,hk,y,hy,hxy⟩
  exact ⟨k,hk,y,hy,hxy.trans (h k)⟩

def dsMetricLoss (Q : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  A*((dsPreviousScale Q n:ℝ)/(dsQuadraticScales Q n:ℝ)) +
    if n = 0 then A/(Q:ℝ) else 0

def dsMetricFactor (Q : ℕ) (A : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1+dsMetricLoss Q A k)

/-- Geometry leaf: construct the two short repairs for a single excursion,
under a previously certified pair of metrics. This no longer includes
the stitching, products, or stochastic process. -/
def DSAnnularPortalLeaf {d : ℕ} (P : DSMultiscaleBlueprint d)
    (Q : ℕ) (A : ℝ) (c g : ℕ → ℕ) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) → ∀ n,
    DSStageMetric (dsMetricPrefix Q c s n) (dsMetricPrefix Q g s n) (dsMetricFactor Q A n) →
    ∃ num den : ℕ, 0 < den ∧ (num:ℝ)/(den:ℝ) ≤ 1+dsMetricLoss Q A n ∧
      DSPortalPair (dsMetricPrefix Q c s n) (dsMetricPrefix Q c s (n+1))
        (dsMetricPrefix Q g s (n+1)) num den

def DSAnnularPatchWithMetricLeaf {d : ℕ} (P : DSMultiscaleBlueprint d)
    (Q : ℕ) (c g : ℕ → ℕ) : Prop :=
  ∀ s : SeedField d, DSAllCarved P.annulus (seedSet s) →
    (∀ n, DSStageMetric (dsMetricPrefix Q c s n) (dsMetricPrefix Q g s n) 2) →
    ∀ k, Nonempty (DSFiniteScalePatchFamily P s k) →
      Nonempty (DSFiniteScalePatchFamily P s (k+1))

theorem ds_annular_uniform_metric_from_portals {d : ℕ} (hd : 2 ≤ d) (Q : ℕ) (A : ℝ)
    (hQ : 2 ≤ Q) (hA : 0 ≤ A) (hQA : 3*A/(Q:ℝ) ≤ 1/2)
    (c g : ℕ → ℕ) (hcg : ∀ n, c n ≤ g n)
    (P : DSMultiscaleBlueprint d) (hportal : DSAnnularPortalLeaf P Q A c g)
    (s : SeedField d) (hs : DSAllCarved P.annulus (seedSet s)) (n : ℕ) :
    DSStageMetric (dsMetricPrefix Q c s n) (dsMetricPrefix Q g s n) 2 := by
  have hE (n : ℕ) : 0 ≤ dsMetricLoss Q A n := by
    unfold dsMetricLoss
    split <;> positivity
  have hF (n : ℕ) : 0 ≤ dsMetricFactor Q A n := by
    apply Finset.prod_nonneg
    intro i hi
    linarith [hE i]
  have hExact (n : ℕ) :
      DSStageMetric (dsMetricPrefix Q c s n) (dsMetricPrefix Q g s n) (dsMetricFactor Q A n) := by
    induction n with
    | zero =>
      have he : dsMetricPrefix Q c s 0 = ∅ := by
        unfold dsMetricPrefix
        rw [ds_rawPrefix_zero,ds_fill_empty hd]
      simp only [he,dsMetricFactor,Finset.range_zero,Finset.prod_empty]
      exact ds_stage_metric_empty _
    | succ n ih =>
      obtain ⟨num,den,hden,hR,hP⟩ := hportal s hs n ih
      have hn := ds_portal_pair_updates_metric hden
        (ds_metricPrefix_mono_radius Q hcg s (n+1))
        (ds_metricPrefix_mono_time Q g s (Nat.le_succ n))
        (hF n) (hE n) hR ih hP
      simpa only [dsMetricFactor,Finset.prod_range_succ,mul_comm] using hn
  have hbase : (∑ k ∈ Finset.range n, (if k=0 then A/(Q:ℝ) else 0)) ≤ A/(Q:ℝ) := by
    cases n with
    | zero => simp; positivity
    | succ n =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  have hS : (∑ k ∈ Finset.range n, dsMetricLoss Q A k) ≤ 1/2 := by
    unfold dsMetricLoss
    rw [Finset.sum_add_distrib]
    calc
      _ ≤ 2*A/(Q:ℝ) + A/(Q:ℝ) :=
        add_le_add (ds_finite_quad_distortion_sum Q n hQ A hA) hbase
      _ = 3*A/(Q:ℝ) := by ring
      _ ≤ _ := hQA
  have hK : dsMetricFactor Q A n ≤ 2 :=
    ds_product_distortion_two _ _ (fun k _ => hE k) hS
  intro x hx y hy
  obtain ⟨⟨m,hm,hml⟩,hl⟩ := hExact n x hx y hy
  exact ⟨⟨m,hm,hml.trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩,
    fun k hk => (hl k hk).trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩

theorem ds_original_from_split_successor (d : ℕ) (hd : 2 ≤ d)
    (Q : ℕ) (hQ : 24 ≤ Q) (hQd : 8*d ≤ Q)
    (A : ℝ) (hA : 0 ≤ A) (hQA : 3*A/(Q:ℝ) ≤ 1/2)
    (b c g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (hcg : ∀ n, c n ≤ g n)
    (hb8 : ∀ n, 8*b n ≤ dsQuadraticScales Q n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (hb0 : d ≤ b 0) (hg0 : 3*d ≤ g 0)
    (κ : ℝ) (hκ : 1 < κ) (hκ' : (4:ℝ)*(d+1) < κ)
    (hPortal : DSAnnularPortalLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ) Q A c g)
    (hPatch : DSAnnularPatchWithMetricLeaf (dsAnnularBlueprint d Q b g hb hg κ hκ) Q c g) :
    Nonempty (ExternalEncapsulation d) := by
  apply ds_original_from_annular_successor d hd Q hQ hQd b g hb hg hb8 hg8 hb0 hg0 κ hκ hκ'
  intro s hs n hn
  exact hPatch s hs
    (ds_annular_uniform_metric_from_portals hd Q A (by omega) hA hQA c g hcg _ hPortal s hs) n hn

#print axioms ds_annular_uniform_metric_from_portals
#print axioms ds_original_from_split_successor
end SIR

open Lean Meta Elab Command
run_cmd liftTermElabM do
  let old ← mkConstWithFreshMVarLevels ``SIR.DSOriginalStatement
  let new ← mkConstWithFreshMVarLevels ``SIR.ds_original_from_split_successor
  forallTelescopeReducing old fun args goal => do
    forallTelescope (← inferType (mkAppN new args)) fun conditions result => do
      unless conditions.size == 21 do throwError "Unexpected split successor arity."
      unless (← isDefEq goal result) do throwError "Split successor differs from original."
      logInfo "The original DS conclusion composes with local portal repair, uniform metrics, and metric-driven finite patch capture."
