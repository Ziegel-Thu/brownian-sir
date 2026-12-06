import DSAnnularLaterPortals
import DSFirstStageMetric

noncomputable section
open Classical Set
namespace SIR

def DSAnnularLaterBudget (d Q : ℕ) (A : ℝ) (c g delta : ℕ → ℕ) : Prop :=
  ∀ k, 0 < k →
    let M := dsPrevGuardSize d Q k
    let P := dsAnnularChangedRadius d Q k (c k)
    let u := dsQuadraticScales Q k
    0 < delta k ∧ 64*(d+1)*g k ≤ u ∧
    d*(P+14*(M+1)+M+2)+d*P ≤ u ∧
    2*delta k+d*(P+7*(M+1)+M+2) ≤ g k ∧
    (dsMacroRepairBudget d P M:ℝ)/(delta k:ℝ) ≤ dsMetricLoss Q A k

theorem ds_factor_two {Q : ℕ} {A : ℝ} (hQ : 2 ≤ Q) (hA : 0 ≤ A)
    (hQA : 3*A/(Q:ℝ) ≤ 1/2) (n : ℕ) : dsMetricFactor Q A n ≤ 2 := by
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
  apply ds_product_distortion_two
  · intro k _
    unfold dsMetricLoss
    split <;> positivity
  · unfold dsMetricLoss
    rw [Finset.sum_add_distrib]
    calc
      _ ≤ 2*A/(Q:ℝ)+A/(Q:ℝ) :=
        add_le_add (ds_finite_quad_distortion_sum Q n hQ A hA) hbase
      _ = 3*A/(Q:ℝ) := by ring
      _ ≤ _ := hQA

theorem ds_stage_metric_mono_constant {d : ℕ} {O G : Set (Lattice d)}
    {J K : ℝ} (h : J ≤ K) (hm : DSStageMetric O G J) :
    DSStageMetric O G K := by
  intro x hx y hy
  obtain ⟨⟨n,hn,hn'⟩,hl⟩ := hm x hx y hy
  exact ⟨⟨n,hn,hn'.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩,
    fun n hn => (hl n hn).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

/-- All geometric metric repairs are proved once the real constants meet
the displayed arithmetic conditions. No metric or path estimate remains a
hypothesis of this branch. -/
theorem ds_portal_leaf_from_numeric_budget {d : ℕ} (hd : 2 ≤ d)
    (M : ℕ) (hM : d ≤ M) (hQ : 128*(d+1)^2 ≤ 8*M)
    (A : ℝ)
    (c g delta : ℕ → ℕ)
    (hc0 : 2*c 0 ≤ M) (hg0 : g 0 = M) (hcbox : d*(c 0+1)+c 0 ≤ 8*M)
    (hA0 : (64:ℝ)*(c 0+1)*(d+2) ≤ A)
    (hQA : 3*A/(8*M:ℕ) ≤ 1/2)
    (hcg : ∀ n, c n ≤ g n) (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales (8*M) n)
    (hLater : DSAnnularLaterBudget d (8*M) A c g delta) (P : DSMultiscaleBlueprint d) :
    DSAnnularPortalLeaf P (8*M) A c g := by
  intro s _ k hOld
  by_cases hk : k = 0
  · subst k
    exact ds_first_portal_with_concrete_loss hd M hM c g hc0 hg0 hcbox A hA0 s
  have hA : 0 ≤ A := (by positivity : 0 ≤ (64:ℝ)*(c 0+1)*(d+2)).trans hA0
  have hOld' := ds_stage_metric_mono_constant (ds_factor_two (by omega) hA hQA k) hOld
  obtain ⟨hden,hgk,hIso,hBuf,hRat⟩ := hLater k (by omega)
  let L := dsMacroRepairBudget d (dsAnnularChangedRadius d (8*M) k (c k)) (dsPrevGuardSize d (8*M) k)
  refine ⟨delta k+L,delta k,hden,?_,
    ds_annular_portals_at_scale hd (8*M) hQ c g hcg hg8 s k (delta k) hgk hOld' hIso hBuf⟩
  push_cast
  rw [add_div,div_self (show (delta k:ℝ) ≠ 0 by positivity)]
  linarith

#print axioms ds_portal_leaf_from_numeric_budget
end SIR
