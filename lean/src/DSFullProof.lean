import DSFinalAnnularStep

noncomputable section
namespace SIR

/-- The exact Dauvergne–Sly external encapsulation statement over the
project's original lattice, clock, and stochastic domination interfaces. -/
theorem dauvergne_sly_encapsulation_verified (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (ExternalEncapsulation d) := by
  obtain ⟨m,hmFloor,hm,hQ,hQd,hg,hg8,hcg,hMetric⟩ :=
    ds_uniform_metrics_exist hd (dsCaptureOuterFactor d) (dsCaptureFloor d+3*d)
  let Q := dsMetricDenomFactor d*m
  let b := dsMetricGrowRadius Q (dsCaptureInnerFactor d)
  let c := dsMetricGrowRadius Q (dsCaptureOuterFactor d)
  let g := dsMetricGuardRadius Q m (dsMetricInitialGuard d m)
  have hFloor : dsCaptureFloor d ≤ Q := by
    have h1 : 1 ≤ dsMetricDenomFactor d := by unfold dsMetricDenomFactor; omega
    have h2 : m ≤ Q := by simpa [Q] using Nat.mul_le_mul_right m h1
    omega
  have hb := ds_growth_radius_mono Q (dsCaptureInnerFactor d) (by omega)
  have hbc (n) : b n ≤ c n := Nat.mul_le_mul_right _ (ds_capture_inner_outer_factor d)
  have hb8 (n) : 8*b n ≤ dsQuadraticScales Q n :=
    (Nat.mul_le_mul_left _ ((hbc n).trans (hcg n))).trans (hg8 n)
  have hL : 1 ≤ dsCaptureL d := by
    unfold dsCaptureL
    have h : 1 ≤ (d+1)^2 := one_le_pow₀ (by omega)
    omega
  have hb0 : d ≤ b 0 := by
    simp [b,dsMetricGrowRadius,dsPreviousScale,dsCaptureInnerFactor]
    exact (by simpa using Nat.mul_le_mul_left d (show 1 ≤ dsCaptureL d+2*d+2 by omega))
  have hc0 : 3*d ≤ c 0 := by
    simp [c,dsMetricGrowRadius,dsPreviousScale,dsCaptureOuterFactor]
    rw [Nat.mul_comm 3 d]
    exact Nat.mul_le_mul_left _ (by omega)
  have hg0 : 3*d ≤ g 0 := by
    simp [g,dsMetricGuardRadius,dsMetricInitialGuard]
    have hh : m ≤ 128*(d+1)*m :=
      by simpa using Nat.mul_le_mul_right m (show 1 ≤ 128*(d+1) by omega)
    omega
  exact ds_original_from_certified_step d Q hd hQ hQd b c g hb hg hb8 hg8
    hb0 hc0 hg0 (dsCaptureKappa d) (ds_capture_kappa_gt_one d) (ds_capture_kappa_large d)
    (ds_final_annular_certified_step hd Q hQ hQd hFloor g hg hcg hg8 hMetric)

#print axioms dauvergne_sly_encapsulation_verified
end SIR
