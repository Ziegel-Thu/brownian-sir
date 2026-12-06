import DSFilledDiameter
import DSConcreteResidualRates

noncomputable section
open Classical Set
namespace SIR

def dsPreviousScale (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dsQuadraticScales Q n

theorem ds_quadscales_ratio (Q : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    Q * dsPreviousScale Q n ≤ dsQuadraticScales Q n := by
  cases n with
  | zero => simp [dsPreviousScale]
  | succ n =>
    change Q * Q^((n+1)^2) ≤ Q^((n+2)^2)
    rw [← pow_succ']
    apply pow_le_pow_right' hQ
    rw [show (n+2)^2 = (n+1)^2 + (2*n+3) by ring]
    omega

theorem ds_quadscales_base_le (Q : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    Q ≤ dsQuadraticScales Q n := by
  change Q ≤ Q^((n+1)^2)
  conv_lhs => rw [← pow_one Q]
  exact pow_le_pow_right' hQ (one_le_pow₀ (n := 2) (by omega : 1 ≤ n+1))

theorem ds_quadscales_budget (Q : ℕ) (hQ : 2 ≤ Q) (n : ℕ) :
    dsRadiusBudget (dsQuadraticScales Q) n ≤ 2 * dsPreviousScale Q n := by
  induction n with
  | zero => simp [dsRadiusBudget,dsPreviousScale]
  | succ n ih =>
    have h := (Nat.mul_le_mul_right (dsPreviousScale Q n) hQ).trans
      (ds_quadscales_ratio Q (by omega) n)
    simp only [dsRadiusBudget,dsPreviousScale]
    omega

theorem ds_concrete_filled_diameter {d : ℕ} (hd : 2 ≤ d) (Q : ℕ)
    (hQ : 24 ≤ Q) (hQd : 8 * d ≤ Q) (b : ℕ → ℕ)
    (hb : ∀ n, 8*b n ≤ dsQuadraticScales Q n)
    (S : Set (Lattice d)) (n : ℕ) {x y : Lattice d}
    (h : ExternalConnectedIn (dsFill (dsRawPrefix (dsQuadraticScales Q) b S n)) x y) :
    dsL1 x y ≤ 2 * (d * dsPreviousScale Q n) := by
  let u := dsQuadraticScales Q
  let R := dsPreviousScale Q
  have hU (n) : 24 * R n ≤ u n :=
    (Nat.mul_le_mul_right (R n) hQ).trans (ds_quadscales_ratio Q (by omega) n)
  have hD (n) : 8 * d ≤ u n := hQd.trans (ds_quadscales_base_le Q (by omega) n)
  have hB (n) : dsRadiusBudget u n ≤ 2 * R n := ds_quadscales_budget Q (by omega) n
  apply ds_filled_diameter_of_raw_star_diameter hd _ (R n) _ h
  intro a z hz
  apply ds_rawPrefix_diameter u b R S DSStarAdjacent d ds_star_symm
    (fun _ _ => ds_star_l1) _ _ _ n hz
  · intro n
    have := hB n
    have := hU n
    omega
  · intro n
    have := hU n
    have := hD n
    have : 8 * b n ≤ u n := hb n
    change R n + 2 * d + 2 * b n ≤ u n
    omega
  · intro n
    have := hB n
    have := hU n
    have := hD n
    have : 8 * b n ≤ u n := hb n
    change 2 * dsRadiusBudget u n + 2*b n + 2*(R n+d) ≤ u n
    omega

#print axioms ds_concrete_filled_diameter
end SIR
