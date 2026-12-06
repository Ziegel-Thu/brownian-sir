import DSConcreteFilledScales
import DSLargeComponentsProbability

noncomputable section
open Classical Set MeasureTheory Filter
open scoped ENNReal
namespace SIR

def dsAnnularBlueprint (d Q : ℕ) (b g : ℕ → ℕ) (hb : Monotone b) (hg : Monotone g)
    (κ : ℝ) (hκ : 1 < κ) : DSMultiscaleBlueprint d where
  annulus := dsLatticeAnnuli (dsQuadraticScales Q)
  inner := fun n x => dsBall (b n) x
  guard := fun n x => dsBall (g n) x
  inner_mono := fun x _ _ h _ hz => hz.trans (hb h)
  guard_mono := fun x _ _ h _ hz => hz.trans (hg h)
  kappa := κ
  kappa_gt_one := hκ

theorem ds_annular_window_card {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q)
    (K : ℕ) (n : ℕ) (x : Lattice d) :
    (dsLatticeBox (K * dsQuadraticScales Q n) x).card ≤
      (((2*K+1)*Q)^d)^((n+1)^2) := by
  let j := (n+1)^2
  have hj : 1 ≤ j := one_le_pow₀ (n := 2) (by omega : 1 ≤ n+1)
  have hu : 1 ≤ Q^j := one_le_pow₀ hQ
  rw [show dsLatticeBox (K * dsQuadraticScales Q n) x =
      lssBox (K * dsQuadraticScales Q n) x from rfl, lssBox_card]
  change (2*(K*Q^j)+1)^d ≤ (((2*K+1)*Q)^d)^j
  have hbase : 2*(K*Q^j)+1 ≤ ((2*K+1)*Q)^j := by
    calc
      _ ≤ (2*K+1)*Q^j := by
        rw [add_mul, one_mul, mul_assoc]
        omega
      _ ≤ (2*K+1)^j * Q^j := by
        apply Nat.mul_le_mul_right
        calc
          2*K+1 = (2*K+1)^1 := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right' (by omega) hj
      _ = _ := (mul_pow _ _ _).symm
  rw [← pow_mul, mul_comm d j, pow_mul]
  exact Nat.pow_le_pow_left hbase d

theorem ds_annular_blueprint_sparse {d : ℕ} (hd : 2 ≤ d) (Q : ℕ)
    (hQ : 24 ≤ Q) (hQd : 8 * d ≤ Q) (b g : ℕ → ℕ)
    (hb : Monotone b) (hg : Monotone g)
    (hb8 : ∀ n, 8 * b n ≤ dsQuadraticScales Q n)
    (hg8 : ∀ n, 8 * g n ≤ dsQuadraticScales Q n)
    (κ : ℝ) (hκ : 1 < κ) :
    DSBlueprintSparse (dsAnnularBlueprint d Q b g hb hg κ hκ) := by
  let u := dsQuadraticScales Q
  let N := dsLatticeAnnuli (d:=d) u
  let r := fun n => 2 * (d * u n)
  let K := 2*d+1
  let M : ℕ := ((2*K+1)*Q)^d
  let L : ℝ := (M : ℝ)^(dsRateBudget 0)
  let P := dsAnnularBlueprint d Q b g hb hg κ hκ
  have heM : 1 ≤ M := one_le_pow₀ (by
    have : 1 ≤ 2*K+1 := by omega
    have : 1 ≤ Q := by omega
    exact one_le_mul_of_one_le_of_one_le ‹1 ≤ 2*K+1› ‹1 ≤ Q›)
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast heM)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨(2*L)⁻¹,2*L,inv_pos.mpr (by positivity),inv_le_one_of_one_le₀ (by linarith),
    by positivity,?_⟩
  intro p hp hp0 ν hν
  letI : IsProbabilityMeasure ν := hν.1
  let H : ℝ≥0∞ := M
  let q := H^(dsRateBudget 0) * ENNReal.ofReal p
  have hH : 1 ≤ H := by
    change 1 ≤ (M : ℝ≥0∞)
    exact_mod_cast heM
  have hHt : H ≠ ∞ := ENNReal.natCast_ne_top _
  have hq_eq : q = ENNReal.ofReal (L*p) := by
    have hl : ENNReal.ofReal L = H^(dsRateBudget 0) := by
      dsimp [L,H]
      rw [ENNReal.ofReal_pow (by positivity)]
      simp
    rw [ENNReal.ofReal_mul hLp.le,hl]
  have hq : q ≤ (2:ℝ≥0∞)⁻¹ := by
    have ht : ENNReal.ofReal ((2:ℝ)⁻¹) = (2:ℝ≥0∞)⁻¹ := by
      simpa using ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)
    rw [hq_eq,← ht]
    apply ENNReal.ofReal_le_ofReal
    have hpdiv : p ≤ 1 / (2*L) := by simpa [one_div] using hp0
    have hh : p * (2*L) ≤ 1 := (le_div_iff₀ (by positivity)).mp hpdiv
    linarith [show (2:ℝ) * (L*p) = p*(2*L) by ring]
  have hW (n : ℕ) (x : Lattice d) :
      ((dsLatticeBox (r n+u n) x).card : ℝ≥0∞) ≤ H^((n+1)^2) := by
    have he : r n + u n = K*u n := by dsimp [r,K]; ring
    rw [he]
    change ((dsLatticeBox (K * dsQuadraticScales Q n) x).card : ℝ≥0∞) ≤
      ((((2*K+1)*Q)^d : ℕ) : ℝ≥0∞)^((n+1)^2)
    exact_mod_cast ds_annular_window_card Q (by omega) K n x
  have hAnn (n : ℕ) (x : Lattice d) :
      ((N n x).card : ℝ≥0∞) ≤ H^((n+1)^2) := by
    apply le_trans ?_ (hW n x)
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_le_card (by
      intro y hy
      apply Fintype.mem_piFinset.mpr
      intro i
      have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      apply Finset.mem_Icc.mpr
      exact ⟨by omega,by omega⟩))
  have htail := ds_residual_doubly_exponential N (ds_latticeSupport_disjoint u)
    ν p hν H hH hHt hAnn
  have htail0 := ds_residual_tail_unweighted N (ds_latticeSupport_disjoint u)
    ν p hν H hH hHt hAnn
  have hdiam (f : ℕ → ℕ) (hf : ∀ n, 8*f n ≤ u n) (S : Set (Lattice d))
      (n : ℕ) (x y : Lattice d)
      (h : ExternalConnectedIn
        (dsFill (dsEngulfBefore N (fun k z => dsBall (f k) z) S (n+1))) x y) :
      dsL1 x y ≤ r n :=
    ds_concrete_filled_diameter hd Q hQ hQd f hf S (n+1) h
  have hball (f : ℕ → ℕ) (hf : ∀ n, 8*f n ≤ u n)
      (n : ℕ) (z y : Lattice d) (h : y ∈ dsBall (f n) z) : dsL1 y z ≤ u n := by
    rw [ds_l1_comm]
    change dsL1 z y ≤ f n at h
    exact h.trans (by have := hf n; omega)
  refine ⟨?_,?_,?_⟩
  · exact ds_residual_vanishes_ae N ν q
      (hq.trans_lt (ENNReal.inv_lt_one.mpr (by norm_num))) htail0
  · exact ds_finite_filled_components_ae N _ r u (hball b hb8) (hdiam b hb8)
      (fun n => H^(dsRateBudget n)) ν q hq
      (fun n x => (hW n x).trans (pow_le_pow_right' hH (by unfold dsRateBudget; omega))) htail
  · let B := {s | 0 ∈ P.guardRegion s}
    have hB : MeasurableSet B := ds_fill_measurable (ds_engulf_measurable P.annulus P.guard) 0
    have hgood := ds_localized_good_measure N (fun n => dsLatticeBox (r n+u n) 0)
      (fun n => H^(dsRateBudget n)) ν q hq
      (fun n => (hW n 0).trans (pow_le_pow_right' hH (by unfold dsRateBudget; omega))) htail B hB
      (fun s hs => ds_fill_localized_of_finite_diameter N _ (seedSet s) r u
        (hball g hg8) (hdiam g hg8 _) 0 hs (by
          change 0 ∉ dsFill (dsRawPrefix u g (seedSet s) 0)
          rw [ds_rawPrefix_zero,ds_fill_empty hd]
          exact notMem_empty _))
    have he : ENNReal.ofReal (1 - 2*L*p) = 1 - 2*q := by
      rw [show 2*L*p = 2*(L*p) by ring,
        ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← hq_eq]
      norm_num [ENNReal.ofReal_one]
    rw [he]
    exact hgood

#print axioms ds_annular_blueprint_sparse
end SIR
