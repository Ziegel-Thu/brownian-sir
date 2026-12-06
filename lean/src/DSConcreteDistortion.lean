import DSDetourUniformProduct

noncomputable section
open Classical Set
namespace SIR

theorem ds_quad_previous_ratio_real (Q n : ℕ) (hQ : 2 ≤ Q) :
    (dsPreviousScale Q (n+1):ℝ) / (dsQuadraticScales Q (n+1):ℝ) ≤
      (Q:ℝ)⁻¹ * (1/2:ℝ)^n := by
  have hQ' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Q := by linarith
  simp only [dsPreviousScale,dsQuadraticScales,Nat.cast_pow]
  have he : (n+1)^2 + (n+1) ≤ (n+1+1)^2 := by
    rw [show (n+1+1)^2 = (n+1)^2 + (2*n+3) by ring]
    omega
  have hpow : (Q:ℝ)^((n+1)^2 + (n+1)) ≤ (Q:ℝ)^((n+1+1)^2) :=
    pow_le_pow_right₀ (by linarith) he
  have h₁ : (Q:ℝ)^((n+1)^2) / (Q:ℝ)^((n+1+1)^2) ≤ ((Q:ℝ)⁻¹)^(n+1) := by
    rw [inv_pow]
    apply (div_le_iff₀ (by positivity)).2
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).2
    simpa [pow_add,mul_comm] using hpow
  have hinv : (Q:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hQ'
  exact h₁.trans (by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv n) (by positivity))

theorem ds_finite_quad_distortion_sum (Q N : ℕ) (hQ : 2 ≤ Q)
    (A : ℝ) (hA : 0 ≤ A) :
    ∑ n ∈ Finset.range N, A * ((dsPreviousScale Q n:ℝ) / (dsQuadraticScales Q n:ℝ)) ≤
      2*A/(Q:ℝ) := by
  let b (n : ℕ) := A * ((dsPreviousScale Q n:ℝ) / (dsQuadraticScales Q n:ℝ))
  have hgo (N : ℕ) :
      (∑ n ∈ Finset.range (N+1), b n) ≤ (2*A/(Q:ℝ)) * (1-(1/2:ℝ)^N) := by
    induction N with
    | zero => simp [b,dsPreviousScale]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hb := mul_le_mul_of_nonneg_left (ds_quad_previous_ratio_real Q N hQ) hA
      change b (N+1) ≤ _ at hb
      rw [pow_succ]
      have he : (2*A/(Q:ℝ))*(1-(1/2:ℝ)^N) + A*((Q:ℝ)⁻¹*(1/2:ℝ)^N) =
          (2*A/(Q:ℝ))*(1-(1/2:ℝ)^N*(1/2:ℝ)) := by
        simp only [div_eq_mul_inv]
        ring
      exact (add_le_add ih hb).trans_eq he
  cases N with
  | zero => simp; positivity
  | succ N =>
    have hh : (1-(1/2:ℝ)^N) ≤ 1 := by
      have : (0:ℝ) ≤ (1/2:ℝ)^N := by positivity
      linarith
    exact (hgo N).trans (by simpa using mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*A/(Q:ℝ) by positivity))

#print axioms ds_quad_previous_ratio_real
#print axioms ds_finite_quad_distortion_sum
end SIR
