import DSLatticeAnnuli
import DSAllCarvedAlmostSure

noncomputable section
open Classical Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def dsQuadraticScales (Q n : ℕ) : ℕ := Q^((n+1)^2)

theorem ds_latticeAnnuli_card {d : ℕ} (u : ℕ → ℕ) (n : ℕ) (x : Lattice d) :
    (dsLatticeAnnuli u n x).card ≤ (2*u n+1)^d :=
  (Finset.card_filter_le _ _).trans_eq (lssBox_card x)

theorem ds_quadraticScales_card {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q)
    (n : ℕ) (x : Lattice d) :
    (dsLatticeAnnuli (dsQuadraticScales Q) n x).card ≤ ((3*Q)^d)^((n+1)^2) := by
  let k := (n+1)^2
  have hk : 1 ≤ k := one_le_pow₀ (by omega : 1 ≤ n+1)
  have h1 : 1 ≤ Q^k := one_le_pow₀ hQ
  refine (ds_latticeAnnuli_card _ _ _).trans ?_
  change (2*Q^k+1)^d ≤ ((3*Q)^d)^k
  have hb : 2*Q^k+1 ≤ (3*Q)^k := by
    calc
      _ ≤ 3*Q^k := by omega
      _ ≤ (3:ℕ)^k * Q^k := Nat.mul_le_mul_right _ (by
        simpa using (pow_le_pow_right' (show (1:ℕ) ≤ 3 by decide) hk))
      _ = (3*Q)^k := by rw [mul_pow]
  rw [← pow_mul, mul_comm d k,pow_mul]
  exact Nat.pow_le_pow_left hb d

theorem ds_quadraticScales_iid_allCarved {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q)
    (ν : Measure (SeedField d)) (p : ℝ) (hν : BernoulliSites d p ν)
    (hp : (((3*Q)^d : ℕ) : ℝ≥0∞)^(dsRateBudget 0) * ENNReal.ofReal p < 1) :
    ∀ᵐ s ∂ν, DSAllCarved (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) := by
  let H : ℝ≥0∞ := ((3*Q)^d : ℕ)
  have hH : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (one_le_pow₀ (show 1 ≤ 3*Q by omega) : 1 ≤ (3*Q)^d)
  have hHt : H ≠ ∞ := ENNReal.natCast_ne_top _
  apply ds_residual_vanishes_ae _ ν _ hp
  exact ds_residual_tail_unweighted _ (ds_latticeSupport_disjoint _) ν p hν H hH hHt
    (fun n x => by dsimp [H]; exact_mod_cast ds_quadraticScales_card Q hQ n x)

#print axioms ds_quadraticScales_iid_allCarved
end SIR
