import DSResidualIndependence

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def dsRateBudget (n : ℕ) : ℕ := (n+1)^2 + 2*(n+1) + 3

theorem dsRateBudget_double (n : ℕ) : (n+1)^2 + dsRateBudget (n+1) = 2 * dsRateBudget n := by
  unfold dsRateBudget
  ring

/-- An explicit polynomial budget avoids any real logarithm or unspecified
constant in converting the square recurrence to a double-exponential tail. -/
theorem ds_residual_doubly_exponential {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (disj : ∀ n x y, y ∈ N n x → Disjoint (dsSupport N n x) (dsSupport N n y))
    (ν : Measure (SeedField d)) (p : ℝ) (hν : BernoulliSites d p ν)
    (H : ℝ≥0∞) (hH : 1 ≤ H) (hHt : H ≠ ∞)
    (hcard : ∀ n x, ((N n x).card : ℝ≥0∞) ≤ H^((n+1)^2)) (n : ℕ) (x : Lattice d) :
    ν (dsResidualEvent N n x) * H^(dsRateBudget n) ≤
      (H^(dsRateBudget 0) * ENNReal.ofReal p)^(2^n) := by
  let q := H^(dsRateBudget 0) * ENNReal.ofReal p
  change ν (dsResidualEvent N n x) * H^(dsRateBudget n) ≤ q^(2^n)
  induction n generalizing x with
  | zero =>
    have h0 : ν (dsResidualEvent N 0 x) = ENNReal.ofReal p := hν.2.2.2.2 x
    rw [h0,pow_zero,pow_one,mul_comm]
  | succ n ih =>
    let c := H^(dsRateBudget n)
    let b := q^(2^n) / c
    have hc0 : c ≠ 0 := pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hH))
    have hct : c ≠ ∞ := ENNReal.pow_ne_top hHt
    have hb (y : Lattice d) : ν (dsResidualEvent N n y) ≤ b :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 (ih y)
    calc
      ν (dsResidualEvent N (n+1) x) * H^(dsRateBudget (n+1)) ≤
          (H^((n+1)^2) * b^2) * H^(dsRateBudget (n+1)) :=
        mul_le_mul_right' ((ds_iid_residual_step N n x (disj n x) ν p hν b hb).trans
          (mul_le_mul_right' (hcard n x) _)) _
      _ = (b * c)^2 := by
        rw [mul_pow]
        change _ = b^2 * (H^(dsRateBudget n))^2
        rw [← pow_mul, mul_comm (dsRateBudget n),← dsRateBudget_double,pow_add]
        simp only [mul_assoc,mul_comm,mul_left_comm]
      _ = q^(2^(n+1)) := by
        have hbc : b * c = q^(2^n) := ENNReal.div_mul_cancel hc0 hct
        rw [hbc,pow_succ' 2, mul_comm 2, pow_mul]

theorem ds_residual_tail_unweighted {d : ℕ}
    (N : ℕ → Lattice d → Finset (Lattice d))
    (disj : ∀ n x y, y ∈ N n x → Disjoint (dsSupport N n x) (dsSupport N n y))
    (ν : Measure (SeedField d)) (p : ℝ) (hν : BernoulliSites d p ν)
    (H : ℝ≥0∞) (hH : 1 ≤ H) (hHt : H ≠ ∞)
    (hcard : ∀ n x, ((N n x).card : ℝ≥0∞) ≤ H^((n+1)^2)) (n : ℕ) (x : Lattice d) :
    ν (dsResidualEvent N n x) ≤ (H^(dsRateBudget 0) * ENNReal.ofReal p)^(2^n) := by
  have Hn : 1 ≤ H^(dsRateBudget n) := one_le_pow₀ hH
  have h : ν (dsResidualEvent N n x) ≤ ν (dsResidualEvent N n x) * H^(dsRateBudget n) := by
    simpa only [mul_one] using (mul_le_mul_left' Hn (ν (dsResidualEvent N n x)))
  exact h.trans (ds_residual_doubly_exponential N disj ν p hν H hH hHt hcard n x)

#print axioms ds_residual_tail_unweighted
end SIR
