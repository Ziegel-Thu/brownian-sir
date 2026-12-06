import DSMetricConcreteConstants

noncomputable section
open Classical Set
namespace SIR

def dsMetricInitialGuard (d m : ℕ) := 128*(d+1)*m

theorem ds_metric_guard_mono (d m : ℕ) (hm : 0 < m) :
    let Q := dsMetricDenomFactor d*m
    Monotone (dsMetricGuardRadius Q m (dsMetricInitialGuard d m)) := by
  let Q := dsMetricDenomFactor d*m
  have hQ : 1 ≤ Q := by dsimp [Q,dsMetricDenomFactor]; exact Nat.succ_le_of_lt (by positivity)
  have hQd : 128*(d+1) ≤ 8*Q := by
    have h1 : dsMetricDenomFactor d ≤ Q := by
      simpa [Q] using Nat.mul_le_mul_left (dsMetricDenomFactor d) (show 1 ≤ m by omega)
    dsimp [dsMetricDenomFactor] at h1
    omega
  dsimp only
  intro j k hjk
  by_cases hj : j = 0
  · subst j
    by_cases hk : k = 0
    · subst k
      rfl
    · unfold dsMetricGuardRadius
      rw [if_pos rfl,if_neg hk]
      have hexp : 1 ≤ (k+1)^2-1 := by
        have : 2 ≤ k+1 := by omega
        have h : 2^2 ≤ (k+1)^2 := Nat.pow_le_pow_left this _
        omega
      have hpow := pow_le_pow_right' hQ hexp
      rw [pow_one] at hpow
      unfold dsMetricInitialGuard dsMetricDelta
      calc
        _ ≤ (8*Q)*m := Nat.mul_le_mul_right _ hQd
        _ = 8*(m*Q) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
  · have hk : k ≠ 0 := by omega
    unfold dsMetricGuardRadius dsMetricDelta
    rw [if_neg hj,if_neg hk]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (pow_le_pow_right' hQ (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) _) _)))

theorem ds_metric_guard_bounded (d m : ℕ) (k : ℕ) :
    let Q := dsMetricDenomFactor d*m
    8*dsMetricGuardRadius Q m (dsMetricInitialGuard d m) k ≤ dsQuadraticScales Q k := by
  let Q := dsMetricDenomFactor d*m
  change 8*dsMetricGuardRadius Q m (dsMetricInitialGuard d m) k ≤ dsQuadraticScales Q k
  by_cases hk : k = 0
  · subst k
    simp [dsMetricGuardRadius,dsMetricInitialGuard,dsQuadraticScales,Q,dsMetricDenomFactor,Nat.mul_assoc] <;> omega
  · unfold dsMetricGuardRadius
    rw [if_neg hk,← ds_metric_delta_mul]
    change 8*(8*dsMetricDelta Q m k) ≤ dsMetricDenomFactor d*dsMetricDelta Q m k
    rw [← Nat.mul_assoc 8 8]
    exact Nat.mul_le_mul_right _ (show 8*8 ≤ dsMetricDenomFactor d by unfold dsMetricDenomFactor; omega)

theorem ds_metric_plus_inside_guard {d : ℕ} (hd : 2 ≤ d) (C m : ℕ)
    (h0 : C ≤ dsMetricInitialGuard d m)
    (hBig : dsMetricDenomFactor d*(d*dsMetricRadiusFactor d C) ≤ dsMetricDenomFactor d*m)
    (k : ℕ) :
    let Q := dsMetricDenomFactor d*m
    dsMetricGrowRadius Q C k ≤ dsMetricGuardRadius Q m (dsMetricInitialGuard d m) k := by
  let Q := dsMetricDenomFactor d*m
  change dsMetricGrowRadius Q C k ≤ dsMetricGuardRadius Q m (dsMetricInitialGuard d m) k
  by_cases hk : k=0
  · subst k
    simpa [dsMetricGrowRadius,dsPreviousScale,dsMetricGuardRadius] using h0
  · let v := dsPreviousScale Q k
    let δ := dsMetricDelta Q m k
    let K := dsMetricRadiusFactor d C
    let F := dsMetricDenomFactor d
    have hF : 0 < F := by dsimp [F,dsMetricDenomFactor]; omega
    have hQ1 : 1 ≤ Q := by
      have hK : 1 ≤ d*K := by dsimp [K,dsMetricRadiusFactor]; exact Nat.succ_le_of_lt (by positivity)
      have he := (Nat.mul_le_mul_left F hK).trans hBig
      change F*1 ≤ Q at he
      omega
    have hv : 1 ≤ v := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact one_le_pow₀ hQ1
    have hr := (Nat.mul_le_mul_right v hBig).trans (ds_quadscales_ratio Q hQ1 k)
    have he : F*δ = dsQuadraticScales Q k := ds_metric_delta_mul _ _ _
    change F*(d*K)*v ≤ dsQuadraticScales Q k at hr
    rw [← he,show F*(d*K)*v = F*((d*K)*v) by ring] at hr
    have h1 := Nat.le_of_mul_le_mul_left hr hF
    have h2 : dsMetricGrowRadius Q C k ≤ (2*C)*v := by
      change C*(v+1) ≤ (2*C)*v
      rw [show (2*C)*v = C*(2*v) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have h3 : 2*C ≤ d*K := by
      have hK : 2*C ≤ K := by dsimp [K,dsMetricRadiusFactor]; omega
      exact hK.trans (by simpa using Nat.mul_le_mul_right K (show 1 ≤ d by omega))
    unfold dsMetricGuardRadius
    rw [if_neg hk]
    exact h2.trans ((Nat.mul_le_mul_right _ h3).trans (h1.trans (by
      change δ ≤ 8*δ
      omega)))

/-- Concrete uniform red and blue metric theorem, not conditional on any
unproved geometric leaf. The box constants may be chosen arbitrarily
large to allow the later dynamical patch construction. -/
theorem ds_metrics_for_chosen_scales {d : ℕ} (hd : 2 ≤ d) (C m : ℕ) (hm : 0 < m)
    (hM : d ≤ dsMetricInitialGuard d m) (hC : 2*C ≤ dsMetricInitialGuard d m)
    (hBox : d*(C+1)+C ≤ dsMetricDenomFactor d*m)
    (hQ : 128*(d+1)^2 ≤ dsMetricDenomFactor d*m)
    (hBig : dsMetricDenomFactor d*(d*dsMetricRadiusFactor d C) ≤ dsMetricDenomFactor d*m)
    (hA : 64*(C+1)*(d+2) ≤ dsMetricLossFactor d C)
    (hQA : 6*dsMetricLossFactor d C ≤ dsMetricDenomFactor d*m)
    (s : SeedField d) (n : ℕ)
    (hs : DSAllCarved (dsLatticeAnnuli (dsQuadraticScales (dsMetricDenomFactor d*m))) (seedSet s)) :
    let Q := dsMetricDenomFactor d*m
    DSStageMetric (dsMetricPrefix Q (dsMetricGrowRadius Q C) s n)
      (dsMetricPrefix Q (dsMetricGuardRadius Q m (dsMetricInitialGuard d m)) s n) 2 := by
  let M := dsMetricInitialGuard d m
  let Q := dsMetricDenomFactor d*m
  let c := dsMetricGrowRadius Q C
  let g := dsMetricGuardRadius Q m M
  let A := (dsMetricLossFactor d C:ℝ)
  have hEq : Q = 8*M := by dsimp [Q,M,dsMetricInitialGuard,dsMetricDenomFactor]; ring
  have hq : 2 ≤ Q := by
    have aux : 1 ≤ (d+1)^2 := one_le_pow₀ (by omega)
    change 128*(d+1)^2 ≤ Q at hQ
    omega
  have hA' : (64:ℝ)*(c 0+1)*(d+2) ≤ A := by
    dsimp [c,A,dsMetricGrowRadius,dsPreviousScale]
    norm_num
    exact_mod_cast hA
  have hr : 3*A/(Q:ℝ) ≤ 1/2 := by
    have hpos : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hh : (6:ℝ)*A ≤ Q := by
      dsimp [A,Q]
      exact_mod_cast hQA
    apply (div_le_iff₀ hpos).2
    linarith
  have hcg := ds_metric_plus_inside_guard hd C m (by omega) hBig
  have hgb := ds_metric_guard_bounded d m
  have hLater := ds_concrete_later_budget hd C m M hm Q rfl hq hBig
  let P := dsAnnularBlueprint d Q g g (ds_metric_guard_mono d m hm) (ds_metric_guard_mono d m hm) 2 (by norm_num)
  have he0 : c 0 = C := by simp [c,dsMetricGrowRadius,dsPreviousScale]
  have hg0 : g 0 = M := by simp [g,dsMetricGuardRadius]
  have hPortal : DSAnnularPortalLeaf P Q A c g := by
    rw [hEq]
    apply ds_portal_leaf_from_numeric_budget hd M hM (by rwa [← hEq])
      A c g (dsMetricDelta Q m) (by rwa [he0]) hg0 (by rw [he0,← hEq]; exact hBox)
      hA' (by rwa [← hEq]) hcg
    · rwa [← hEq]
    · rwa [← hEq]
  exact ds_annular_uniform_metric_from_portals hd Q A hq (by positivity) hr c g hcg P hPortal s hs n

#print axioms ds_metrics_for_chosen_scales
end SIR
