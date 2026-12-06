import DSFirstStagePortals

noncomputable section
open Classical Set
namespace SIR

/-- The geometric repair leaf is completely populated at the real first
annular stage, including the quantitative O(1/Q) loss. -/
theorem ds_first_portal_with_concrete_loss {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (hM : d ≤ M)
    (c g : ℕ → ℕ) (hc : 2*c 0 ≤ M) (hg : g 0 = M)
    (hsmall : d*(c 0+1)+c 0 ≤ 8*M)
    (A : ℝ) (hA : (64:ℝ)*(c 0+1)*(d+2) ≤ A) (s : SeedField d) :
    ∃ num den : ℕ, 0 < den ∧ (num:ℝ)/(den:ℝ) ≤ 1+dsMetricLoss (8*M) A 0 ∧
      DSPortalPair (dsMetricPrefix (8*M) c s 0) (dsMetricPrefix (8*M) c s 1)
        (dsMetricPrefix (8*M) g s 1) num den := by
  have hMp : 0 < M := by omega
  let r := c 0
  let L := 4*(r+1)*(d+2)
  have hr : 2*r ≤ M := hc
  have hden : 0 < M-r := by omega
  have hpair := ds_annular_first_metric_portals hd (8*M) c g
    (by rw [hg]; omega) (by rw [hg]; omega) hsmall s
  rw [hg] at hpair
  refine ⟨M-r+L,M-r,hden,?_,hpair⟩
  have hMp' : (0:ℝ) < M := by exact_mod_cast hMp
  have hr' : (2:ℝ)*(r:ℝ) ≤ M := by exact_mod_cast hr
  have hsub : r ≤ M := by omega
  have hL : (16:ℝ)*L ≤ A := by
    dsimp [L,r]
    push_cast
    convert hA using 1 <;> ring
  have hL0 : (0:ℝ) ≤ L := by positivity
  simp only [dsMetricLoss,dsPreviousScale,Nat.cast_zero,zero_div,mul_zero,if_pos rfl,zero_add]
  push_cast [Nat.cast_sub hsub]
  have hD : (0:ℝ) < (M:ℝ)-(r:ℝ) := by linarith
  calc
    _ = 1 + (L:ℝ)/((M:ℝ)-(r:ℝ)) := by
      rw [add_div,div_self hD.ne']
    _ ≤ 1 + A/(8*(M:ℝ)) := by
      have hq : (L:ℝ)/((M:ℝ)-(r:ℝ)) ≤ A/(8*(M:ℝ)) := by
        apply (div_le_div_iff₀ hD (by positivity)).2
        have ha0 : 0 ≤ A := (by positivity : 0 ≤ (16:ℝ)*L) |>.trans hL
        nlinarith [mul_nonneg ha0 (show 0 ≤ (M:ℝ)-2*(r:ℝ) by linarith),
          mul_nonneg (show 0 ≤ A-(16:ℝ)*L by linarith) hMp'.le]
      linarith

theorem ds_first_metric_concrete {d : ℕ} (hd : 2 ≤ d) (M : ℕ) (hM : d ≤ M)
    (c g : ℕ → ℕ) (hc : 2*c 0 ≤ M) (hg : g 0 = M)
    (hsmall : d*(c 0+1)+c 0 ≤ 8*M)
    (A : ℝ) (hA : (64:ℝ)*(c 0+1)*(d+2) ≤ A) (s : SeedField d) :
    DSStageMetric (dsMetricPrefix (8*M) c s 1) (dsMetricPrefix (8*M) g s 1)
      (1+dsMetricLoss (8*M) A 0) := by
  obtain ⟨num,den,hdn,hR,hp⟩ := ds_first_portal_with_concrete_loss hd M hM c g hc hg hsmall A hA s
  have he : dsMetricPrefix (8*M) c s 0 = ∅ := by
    unfold dsMetricPrefix
    rw [ds_rawPrefix_zero,ds_fill_empty hd]
  have hp0 : DSStageMetric (dsMetricPrefix (8*M) c s 0) (dsMetricPrefix (8*M) g s 0) 1 := by
    rw [he]
    exact ds_stage_metric_empty _
  have hnon : 0 ≤ dsMetricLoss (8*M) A 0 := by
    have hA' : 0 ≤ A := (by positivity : 0 ≤ (64:ℝ)*(c 0+1)*(d+2)).trans hA
    simp [dsMetricLoss,dsPreviousScale]
    positivity
  have hsub : dsMetricPrefix (8*M) c s 1 ⊆ dsMetricPrefix (8*M) g s 1 := by
    rw [ds_metricPrefix_one_eq_cloud _ hd c (by omega),
      ds_metricPrefix_one_eq_cloud _ hd g (by rw [hg]; omega)]
    apply ds_cloud_subset_radius
    rw [hg]; omega
  have hm := ds_portal_pair_updates_metric hdn hsub
    (ds_metricPrefix_mono_time (8*M) g s (by decide : 0 ≤ 1))
    (show 0 ≤ (1:ℝ) by norm_num) hnon hR hp0 hp
  simpa only [mul_one] using hm

#print axioms ds_first_portal_with_concrete_loss
#print axioms ds_first_metric_concrete
end SIR
