import DSUniformAnnularMetrics

noncomputable section
open Classical Set
namespace SIR

theorem ds_metric_loss_factor_base_le (d C : ℕ) :
    64*(C+1)*(d+2) ≤ dsMetricLossFactor d C := by
  let F := dsMetricDenomFactor d
  let K := dsMetricRadiusFactor d C
  have hF : 2 ≤ F := by dsimp [F,dsMetricDenomFactor]; omega
  have hK : C+1 ≤ K := by dsimp [K,dsMetricRadiusFactor]; omega
  have h1 : d+2 ≤ F*(d+1) :=
    (show d+2 ≤ 2*(d+1) by omega).trans (Nat.mul_le_mul_right _ hF)
  calc
    _ ≤ 64*K*(F*(d+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) h1
    _ = _ := by unfold dsMetricLossFactor dsMetricRepairFactor; change _ = F*(64*(d+1)*K); ring

/-- The scale requirements are simultaneously satisfiable for every growth
constant C, with arbitrarily large baseline m. Only arithmetic bounds on
m are needed; any additional geometric scale requirements can strengthen
the floor without disturbing the metric proof. -/
theorem ds_uniform_metrics_exist {d : ℕ} (hd : 2 ≤ d) (C floor : ℕ) :
    ∃ m ≥ floor, 0 < m ∧
      let Q := dsMetricDenomFactor d*m
      let c := dsMetricGrowRadius Q C
      let g := dsMetricGuardRadius Q m (dsMetricInitialGuard d m)
      24 ≤ Q ∧ 8*d ≤ Q ∧ Monotone g ∧ (∀ n, 8*g n ≤ dsQuadraticScales Q n) ∧
      (∀ n, c n ≤ g n) ∧
      (∀ s : SeedField d, DSAllCarved (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) →
        ∀ n, DSStageMetric (dsMetricPrefix Q c s n) (dsMetricPrefix Q g s n) 2) := by
  let F := dsMetricDenomFactor d
  let K := dsMetricRadiusFactor d C
  let A := dsMetricLossFactor d C
  let m := floor+1+d+2*C+d*(C+1)+C+128*(d+1)^2+d*K+6*A
  let Q := F*m
  let M := dsMetricInitialGuard d m
  have hF : 1 ≤ F := by dsimp [F,dsMetricDenomFactor]; omega
  have hQm : m ≤ Q := by simpa [Q] using Nat.mul_le_mul_right m hF
  have hMm : m ≤ M := by
    dsimp [M,dsMetricInitialGuard]
    simpa using Nat.mul_le_mul_right m (show 1 ≤ 128*(d+1) by omega)
  have hmp : 0 < m := by dsimp [m]; omega
  have hBig : F*(d*K) ≤ Q := Nat.mul_le_mul_left F (by dsimp [m]; omega)
  have hQt : 128*(d+1)^2 ≤ Q := (by dsimp [m]; omega : 128*(d+1)^2 ≤ m).trans hQm
  have hCoeff : d ≤ (d+1)^2 := by nlinarith [sq_nonneg (d:ℤ)]
  have h24 : 24 ≤ Q := by
    have h : 1 ≤ (d+1)^2 := one_le_pow₀ (by omega)
    omega
  have h8d : 8*d ≤ Q := by omega
  refine ⟨m,(by dsimp [m]; omega),hmp,h24,h8d,ds_metric_guard_mono d m hmp,
    ds_metric_guard_bounded d m,ds_metric_plus_inside_guard hd C m (by dsimp [m] at hMm; omega)
      hBig,?_⟩
  intro s hs n
  have hBox : d*(C+1)+C ≤ Q := (show d*(C+1)+C ≤ m by dsimp [m]; omega).trans hQm
  have h6 : 6*A ≤ Q := (show 6*A ≤ m by dsimp [m]; omega).trans hQm
  exact ds_metrics_for_chosen_scales hd C m hmp (by dsimp [m] at hMm; omega)
    (by dsimp [m] at hMm; omega) hBox hQt hBig (ds_metric_loss_factor_base_le d C) h6 s n hs

#print axioms ds_uniform_metrics_exist
end SIR
