import DSMetricArithmeticInterface

noncomputable section
open Classical Set
namespace SIR

def dsMetricDenomFactor (d : ℕ) : ℕ := 1024*(d+1)
def dsMetricRadiusFactor (d C : ℕ) : ℕ := 2*C+64*(d+1)
def dsMetricRepairFactor (d C : ℕ) : ℕ := 64*(d+1)*dsMetricRadiusFactor d C
def dsMetricLossFactor (d C : ℕ) : ℕ := dsMetricDenomFactor d*dsMetricRepairFactor d C

def dsMetricGrowRadius (Q C : ℕ) (n : ℕ) : ℕ := C*(dsPreviousScale Q n+1)

def dsMetricDelta (Q m k : ℕ) : ℕ := m*Q^((k+1)^2-1)

def dsMetricGuardRadius (Q m M : ℕ) (k : ℕ) : ℕ :=
  if k=0 then M else 8*dsMetricDelta Q m k

theorem ds_metric_delta_mul (F m k : ℕ) :
    F*dsMetricDelta (F*m) m k = dsQuadraticScales (F*m) k := by
  unfold dsMetricDelta dsQuadraticScales
  rw [← Nat.mul_assoc, ← pow_succ']
  have h : 1 ≤ (k+1)^2 := one_le_pow₀ (by omega)
  rw [Nat.sub_add_cancel h]

theorem ds_macro_budget_bound {d Q k C : ℕ} (hQ : 2 ≤ Q) (hk : 0 < k) :
    let v := dsPreviousScale Q k
    let P := dsAnnularChangedRadius d Q k (dsMetricGrowRadius Q C k)
    let M := dsPrevGuardSize d Q k
    let K := dsMetricRadiusFactor d C
    (P+14*(M+1)+M+2 ≤ K*v) ∧
    (dsMacroRepairBudget d P M ≤ dsMetricRepairFactor d C*v) := by
  let v := dsPreviousScale Q k
  let P := dsAnnularChangedRadius d Q k (dsMetricGrowRadius Q C k)
  let M := dsPrevGuardSize d Q k
  let K := dsMetricRadiusFactor d C
  have hv : 1 ≤ v := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact one_le_pow₀ (by omega : 1 ≤ Q)
  have hr : dsMetricGrowRadius Q C k ≤ (2*C)*v := by
    change C*(v+1) ≤ (2*C)*v
    rw [show (2*C)*v=C*(2*v) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hd : d ≤ d*v := by simpa using Nat.mul_le_mul_left d hv
  have hA : 2*dsRadiusBudget (dsQuadraticScales Q) k ≤ 4*v := by
    have hh := ds_quadscales_budget Q hQ k
    change dsRadiusBudget (dsQuadraticScales Q) k ≤ 2*v at hh
    omega
  have hbig : P+14*(M+1)+M+2 ≤ K*v := by
    dsimp only [P,dsAnnularChangedRadius,K,dsMetricRadiusFactor,M,dsPrevGuardSize]
    change _ + dsMetricGrowRadius Q C k + 2*(d*v)+d + 14*(2*(d*v)+1)+2*(d*v)+2 ≤ _
    rw [show (2*C+64*(d+1))*v = (2*C)*v + 64*(d*v)+64*v by ring]
    omega
  have hr1 : P+7*(M+1)+1 ≤ K*v := by omega
  have hm1 : M+1 ≤ K*v := by omega
  have hr2 : P+7*(M+1)+M+2 ≤ K*v := by omega
  have hB : dsMacroRepairBudget d P M ≤ dsMetricRepairFactor d C*v := by
    unfold dsMacroRepairBudget dsMetricRepairFactor
    change _ ≤ 64*(d+1)*K*v
    calc
      _ ≤ 2*(3*(4*(K*v)*(d+1)+2*(d*(K*v)))+2*(K*v)) + 2*(d*(K*v)) := by
        gcongr
      _ = (38*d+28)*(K*v) := by ring
      _ ≤ _ := by
        rw [Nat.mul_assoc _ K v]
        exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hbig,hB⟩

theorem ds_concrete_later_budget {d : ℕ} (hd : 2 ≤ d) (C m M : ℕ) (hm : 0 < m)
    (Q : ℕ) (hQe : Q = dsMetricDenomFactor d*m) (hQ : 2 ≤ Q)
    (hLarge : dsMetricDenomFactor d*(d*dsMetricRadiusFactor d C) ≤ Q) :
    DSAnnularLaterBudget d Q (dsMetricLossFactor d C : ℝ) (dsMetricGrowRadius Q C)
      (dsMetricGuardRadius Q m M) (dsMetricDelta Q m) := by
  intro k hk
  let v := dsPreviousScale Q k
  let P := dsAnnularChangedRadius d Q k (dsMetricGrowRadius Q C k)
  let N := dsPrevGuardSize d Q k
  let K := dsMetricRadiusFactor d C
  let F := dsMetricDenomFactor d
  let L := dsMetricRepairFactor d C
  let U := dsQuadraticScales Q k
  let δ := dsMetricDelta Q m k
  have hv : 1 ≤ v := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact one_le_pow₀ (by omega : 1 ≤ Q)
  have hD0 : 0 < δ := by dsimp [δ,dsMetricDelta]; positivity
  have hU : F*δ = U := by
    dsimp [F,δ,U]
    rw [hQe]
    exact ds_metric_delta_mul _ _ _
  have hF : 0 < F := by dsimp [F,dsMetricDenomFactor]; omega
  have hF2 : 2 ≤ F := by dsimp [F,dsMetricDenomFactor]; omega
  have hR := ds_quadscales_ratio Q (by omega) k
  have hsmall : d*(K*v) ≤ δ := by
    have hmul := (Nat.mul_le_mul_right v hLarge).trans hR
    change F*(d*K)*v ≤ U at hmul
    rw [← hU,show F*(d*K)*v = F*(d*(K*v)) by ring] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hF
  have ⟨hbox,hbudget⟩ := ds_macro_budget_bound (d:=d) (C:=C) hQ hk
  change P+14*(N+1)+N+2 ≤ K*v at hbox
  change dsMacroRepairBudget d P N ≤ L*v at hbudget
  have hbox₁ : d*(P+14*(N+1)+N+2) ≤ δ := (Nat.mul_le_mul_left _ hbox).trans hsmall
  have hbox₂ : d*P ≤ δ := (Nat.mul_le_mul_left d (by omega : P ≤ K*v)).trans hsmall
  have hbox₃ : d*(P+7*(N+1)+N+2) ≤ δ :=
    (Nat.mul_le_mul_left d (by omega : P+7*(N+1)+N+2 ≤ K*v)).trans hsmall
  have hg : dsMetricGuardRadius Q m M k = 8*δ := if_neg hk.ne'
  dsimp only
  change 0 < δ ∧ 64*(d+1)*dsMetricGuardRadius Q m M k ≤ U ∧
    d*(P+14*(N+1)+N+2)+d*P ≤ U ∧
    2*δ+d*(P+7*(N+1)+N+2) ≤ dsMetricGuardRadius Q m M k ∧ _
  rw [hg]
  refine ⟨hD0,?_,?_,by omega,?_⟩
  · have he : 64*(d+1)*(8*δ) = (512*(d+1))*δ := by ring
    rw [he,← hU]
    exact Nat.mul_le_mul_right _ (by dsimp [F,dsMetricDenomFactor]; omega)
  · have hh : 2*δ ≤ U := hU ▸ Nat.mul_le_mul_right δ hF2
    omega
  · have hD' : (0:ℝ) < δ := by exact_mod_cast hD0
    have hF' : (0:ℝ) < F := by exact_mod_cast hF
    have hU' : (U:ℝ) = (F:ℝ)*(δ:ℝ) := by exact_mod_cast hU.symm
    have hL' : (dsMacroRepairBudget d P N:ℝ) ≤ (L:ℝ)*(v:ℝ) := by exact_mod_cast hbudget
    change (dsMacroRepairBudget d P N:ℝ)/(δ:ℝ) ≤ dsMetricLoss Q (dsMetricLossFactor d C:ℝ) k
    rw [dsMetricLoss,if_neg hk.ne',add_zero]
    change _ ≤ (F*L:ℕ) * ((v:ℝ)/(U:ℝ))
    push_cast
    rw [hU']
    calc
      _ ≤ ((L:ℝ)*(v:ℝ))/(δ:ℝ) := div_le_div_of_nonneg_right hL' hD'.le
      _ = _ := by field_simp [hD'.ne',hF'.ne'] <;> ring

#print axioms ds_concrete_later_budget
end SIR
