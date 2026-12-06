import LSSFiniteCylinderBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def lssBox {d : ℕ} (k : ℕ) (i : Lattice d) : Finset (Lattice d) :=
  Fintype.piFinset (fun j => Finset.Icc (i j - (k : ℤ)) (i j + (k : ℤ)))

theorem lssBox_card {d k : ℕ} (i : Lattice d) :
    (lssBox k i).card = (2*k+1)^d := by
  rw [lssBox,Fintype.card_piFinset]
  have he (j : Fin d) : (Finset.Icc (i j - (k : ℤ)) (i j + (k : ℤ))).card = 2*k+1 := by
    rw [Int.card_Icc,show i j + (k : ℤ) + 1 - (i j - k) = ((2*k+1 : ℕ) : ℤ) by push_cast; ring,Int.toNat_natCast]
  simp [he]

theorem lss_far_separated {d k : ℕ} {i : Lattice d} {F : Set (Lattice d)}
    (hF : ∀ j ∈ F, j ∉ lssBox k i) :
    ExternalSeparated d k {i} F := by
  intro x hx y hy
  have hxi : x = i := hx
  subst x
  by_contra! h
  apply hF y hy
  apply Fintype.mem_piFinset.mpr
  intro j
  have hh := abs_le.mp (h j)
  rw [Finset.mem_Icc]
  omega

def lssFar {d : ℕ} (k : ℕ) (i : Lattice d) (I : Finset (Lattice d)) :=
  I.filter (fun j => j ∉ lssBox k i)

def lssNearZeros {d : ℕ} (k : ℕ) (i : Lattice d) (I : Finset (Lattice d))
    (b : Lattice d → Bool) :=
  I.filter (fun j => j ∈ lssBox k i ∧ b j = false)

def lssNearOnes {d : ℕ} (k : ℕ) (i : Lattice d) (I : Finset (Lattice d))
    (b : Lattice d → Bool) :=
  I.filter (fun j => j ∈ lssBox k i ∧ b j = true)

/-- These two estimates are exactly the product sprinkling and distant
independence calculations, with no inductive hypothesis about the field. -/
def LSSNoiseCylinderEstimates {d : ℕ} (ν : Measure (SeedField d)) (k : ℕ)
    (q ε : ℝ≥0∞) : Prop :=
  ∀ (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool), i ∉ I →
    ν ({s | s i = true} ∩ lssCylinder I b) ≤
      ε * ν (lssCylinder (lssFar k i I) b) + q * ν (lssCylinder I b) ∧
    q^(lssNearOnes k i I b).card *
      ν (lssCylinder (lssFar k i I ∪ lssNearZeros k i I b) b) ≤ ν (lssCylinder I b)

private theorem lss_pow_antitone {p : ℝ≥0∞} (hp : p ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    p^n ≤ p^m :=
  pow_le_pow_of_le_one bot_le hp hmn

/-- Close the conditional bound in the perturbed field by strong induction
on the size of the conditioned cylinder. Nonzero conditioning is not
assumed, and the bound is uniform in location and all bit patterns. -/
theorem lss_finiteConditionalUpper_of_noise_estimates
    {d : ℕ} (ν : Measure (SeedField d)) [IsFiniteMeasure ν]
    (k : ℕ) (p q ε : ℝ≥0∞) (hq : q ≤ p) (hp : p ≤ 1) (hpf : p ≠ ∞)
    (hbudget : ε ≤ (p-q) * (q*(1-p))^((2*k+1)^d))
    (hnoise : LSSNoiseCylinderEstimates ν k q ε) :
    ∀ (i : Lattice d) (I : Finset (Lattice d)) (b : Lattice d → Bool), i ∉ I →
      ν ({s | s i = true} ∩ lssCylinder I b) ≤ p * ν (lssCylinder I b) := by
  suffices h : ∀ n : ℕ, LSSConditionalBelowCard ν p n from
    fun i I b hi => h (I.card+1) i I b hi (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i I b hi hI
    let F := lssFar k i I
    let Z := lssNearZeros k i I b
    let B := lssNearOnes k i I b
    let m := (2*k+1)^d
    let C := lssCylinder I b
    have hFZ : Disjoint F Z := by
      apply Finset.disjoint_left.mpr
      intro j hjF hjZ
      exact (Finset.mem_filter.mp hjF).2 (Finset.mem_filter.mp hjZ).2.1
    have hz (j : Lattice d) (hj : j ∈ Z) : b j = false :=
      (Finset.mem_filter.mp hj).2.2
    have hFZI : F ∪ Z ⊆ I :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hZ : Z.card ≤ m := by
      change Z.card ≤ (2*k+1)^d
      rw [← lssBox_card (k := k) i]
      exact Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2.1)
    have hB : B.card ≤ m := by
      change B.card ≤ (2*k+1)^d
      rw [← lssBox_card (k := k) i]
      exact Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2.1)
    have hzero := lss_add_zeros_lower ν p I.card (ih I.card hI) F Z b hFZ hz
      (Finset.card_le_card hFZI)
    obtain ⟨hNumer,hDenom⟩ := hnoise i I b hi
    have hDenom' : (q*(1-p))^m * ν (lssCylinder F b) ≤ ν C := by
      calc
        _ = (q^m*(1-p)^m) * ν (lssCylinder F b) := by rw [mul_pow]
        _ ≤ (q^B.card*(1-p)^Z.card) * ν (lssCylinder F b) :=
          mul_le_mul_right' (mul_le_mul'
            (lss_pow_antitone (hq.trans hp) hB)
            (lss_pow_antitone (tsub_le_self) hZ)) _
        _ = q^B.card * ((1-p)^Z.card * ν (lssCylinder F b)) := by rw [mul_assoc]
        _ ≤ q^B.card * ν (lssCylinder (F ∪ Z) b) := mul_le_mul_left' hzero _
        _ ≤ ν C := hDenom
    have hpq : (p-q)+q = p := tsub_add_cancel_of_le hq
    calc
      _ ≤ ε * ν (lssCylinder F b) + q * ν C := hNumer
      _ ≤ ((p-q) * (q*(1-p))^m) * ν (lssCylinder F b) + q * ν C :=
        add_le_add (mul_le_mul_right' hbudget _) le_rfl
      _ = (p-q) * ((q*(1-p))^m * ν (lssCylinder F b)) + q * ν C := by rw [mul_assoc]
      _ ≤ (p-q) * ν C + q * ν C := add_le_add (mul_le_mul_left' hDenom' _) le_rfl
      _ = p * ν C := by rw [← add_mul,hpq]

#print axioms lssBox_card
#print axioms lss_finiteConditionalUpper_of_noise_estimates
end SIR
