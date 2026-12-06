import DSActualMacroLocal

noncomputable section
open Classical Set
namespace SIR

def dsCaptureL (d : ℕ) := 64*(d+1)^2
def dsCaptureInnerFactor (d : ℕ) := d*(dsCaptureL d+2*d+2)
def dsCaptureOuterFactor (d : ℕ) := d*(dsCaptureL d+16*d+11)
def dsCaptureFloor (d : ℕ) := 2*dsCaptureOuterFactor d+2*d+2
def dsCaptureRedFactor (d : ℕ) :=
  2*(3*(4*(dsCaptureL d+1)*(d+1)+2*(d*(2*d+1)))+2*(2*d+1))
def dsCaptureKappa (d : ℕ) : ℝ := (dsCaptureRedFactor d:ℝ)+4*((d:ℝ)+1)+1

theorem ds_capture_inner_outer_factor (d : ℕ) : dsCaptureInnerFactor d ≤ dsCaptureOuterFactor d := by
  unfold dsCaptureInnerFactor dsCaptureOuterFactor
  exact Nat.mul_le_mul_left _ (by omega)

theorem ds_capture_kappa_large (d : ℕ) : (4:ℝ)*((d:ℝ)+1) < dsCaptureKappa d := by
  unfold dsCaptureKappa
  have h : (0:ℝ) ≤ dsCaptureRedFactor d := by positivity
  linarith

theorem ds_capture_kappa_gt_one (d : ℕ) : 1 < dsCaptureKappa d := by
  have h := ds_capture_kappa_large d
  have h' : (0:ℝ) ≤ d := by positivity
  linarith

theorem ds_previous_scale_mono (Q : ℕ) (hQ : 1 ≤ Q) : Monotone (dsPreviousScale Q) := by
  intro n m h
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      change Q^((n+1)^2) ≤ Q^((m+1)^2)
      exact pow_le_pow_right' hQ (Nat.pow_le_pow_left (by omega) _)

theorem ds_growth_radius_mono (Q A : ℕ) (hQ : 1 ≤ Q) :
    Monotone (dsMetricGrowRadius Q A) := by
  intro n m h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (ds_previous_scale_mono Q hQ h) _)

theorem ds_macro_numeric_bounds {d v : ℕ} (hd : 2 ≤ d) (hv : 1 ≤ v) :
    let small := 4*v
    let large := dsCaptureL d*v
    let M := 2*(d*v)
    let outer := large+8*M+10
    small ≤ large ∧
    large+M+2+7*(M+1) ≤ outer ∧
    large+M+1+1 ≤ outer ∧
    d*(large+M+1) ≤ dsCaptureInnerFactor d*(v+1) ∧
    d*outer ≤ dsCaptureOuterFactor d*v ∧
    d*(small+M+2)+(M+1)+2*v+7*(M+1) ≤ large+1 ∧
    dsDynamicRedBudget d large M ≤ dsCaptureRedFactor d*v := by
  let small := 4*v
  let large := dsCaptureL d*v
  let M := 2*(d*v)
  let outer := large+8*M+10
  have hL : 4 ≤ dsCaptureL d := by
    unfold dsCaptureL
    have h : 1 ≤ (d+1)^2 := one_le_pow₀ (by omega)
    omega
  have hM1 : M+1 ≤ (2*d+1)*v := by
    dsimp [M]
    rw [show (2*d+1)*v = 2*(d*v)+v by ring]
    omega
  have hl1 : large+1 ≤ (dsCaptureL d+1)*v := by
    dsimp [large]
    rw [Nat.add_mul,one_mul]
    omega
  have hb : large+M+1 ≤ (dsCaptureL d+2*d+2)*v := by
    dsimp [large,M]
    rw [show (dsCaptureL d+2*d+2)*v = dsCaptureL d*v+2*(d*v)+2*v by ring]
    omega
  have ho : outer ≤ (dsCaptureL d+16*d+11)*v := by
    dsimp [outer,large,M]
    rw [show (dsCaptureL d+16*d+11)*v = dsCaptureL d*v+16*(d*v)+11*v by ring]
    omega
  have hp : d*(small+M+2) ≤ (d*(2*d+6))*v := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp [small,M]
    rw [show (2*d+6)*v = 2*(d*v)+6*v by ring]
    omega
  have hFar : d*(small+M+2)+(M+1)+2*v+7*(M+1) ≤ large+1 := by
    calc
      _ ≤ (d*(2*d+6))*v+(2*d+1)*v+2*v+7*((2*d+1)*v) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp hM1) le_rfl) (Nat.mul_le_mul_left _ hM1)
      _ = (2*d*d+22*d+10)*v := by ring
      _ ≤ large := Nat.mul_le_mul_right _ (by unfold dsCaptureL; nlinarith [sq_nonneg (d:ℤ)])
      _ ≤ _ := by omega
  have hRed : dsDynamicRedBudget d large M ≤ dsCaptureRedFactor d*v := by
    unfold dsDynamicRedBudget
    calc
      _ ≤ 2*(3*(4*((dsCaptureL d+1)*v)*(d+1)+2*(d*((2*d+1)*v)))+2*((2*d+1)*v)) := by gcongr
      _ = _ := by unfold dsCaptureRedFactor; ring
  refine ⟨Nat.mul_le_mul_right _ hL,by omega,by omega,?_,?_,hFar,hRed⟩
  · unfold dsCaptureInnerFactor
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · unfold dsCaptureOuterFactor
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ho

theorem ds_clock_from_red_factor {d v n : ℕ} (hv : 0 < v) (hN : n ≤ dsCaptureRedFactor d*v)
    {r ξ : ℝ} (hr : 0 < r) (hκ : dsCaptureKappa d = ξ/r) :
    (n:ℝ)*r < (v:ℝ)*ξ := by
  have hcast : (n:ℝ) ≤ (dsCaptureRedFactor d:ℝ)*(v:ℝ) := by exact_mod_cast hN
  have hK : (dsCaptureRedFactor d:ℝ) < dsCaptureKappa d := by
    unfold dsCaptureKappa
    have h : (0:ℝ) ≤ d := by positivity
    linarith
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hξ : dsCaptureKappa d*r = ξ := by rw [hκ,div_mul_cancel₀ _ hr.ne']
  calc
    _ ≤ ((dsCaptureRedFactor d:ℝ)*(v:ℝ))*r := mul_le_mul_of_nonneg_right hcast hr.le
    _ < (dsCaptureKappa d*(v:ℝ))*r := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hK hv') hr
    _ = _ := by rw [show dsCaptureKappa d*(v:ℝ)*r = (v:ℝ)*(dsCaptureKappa d*r) by ring,hξ]

#print axioms ds_macro_numeric_bounds
#print axioms ds_clock_from_red_factor
end SIR
