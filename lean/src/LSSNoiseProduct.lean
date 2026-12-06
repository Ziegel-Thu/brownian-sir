import LSSFiniteNoiseInduction
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def lssBernoulliProduct (d : ℕ) (p : unitInterval) : Measure (SeedField d) :=
  Measure.infinitePi (fun _ : Lattice d => bernoulliMeasure true false p)

instance lssBernoulliProduct_prob (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (lssBernoulliProduct d p) := by
  unfold lssBernoulliProduct
  infer_instance

theorem lssBernoulliProduct_indep (d : ℕ) (p : unitInterval) :
    iIndepFun (fun i (s : SeedField d) => s i) (lssBernoulliProduct d p) :=
  iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)

def lssSiteTrue {d : ℕ} (i : Lattice d) : Set (SeedField d) := {s | s i = true}

theorem lssSiteTrue_measurable {d : ℕ} (i : Lattice d) : MeasurableSet (lssSiteTrue i) :=
  (show Measurable (fun s : SeedField d => s i) from measurable_pi_apply i) (measurableSet_singleton true)

theorem lssBernoulliProduct_true (d : ℕ) (p : unitInterval) (i : Lattice d) :
    lssBernoulliProduct d p (lssSiteTrue i) = ENNReal.ofReal p.val := by
  change (lssBernoulliProduct d p) ((fun s : SeedField d => s i) ⁻¹' {true}) = _
  rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true)]
  rw [lssBernoulliProduct,Measure.infinitePi_map_eval]
  simp [unitInterval.toNNReal,ENNReal.ofReal]
  apply Subtype.ext
  change p.val = ((p.val.toNNReal : NNReal) : ℝ)
  exact (Real.coe_toNNReal _ p.property.1).symm

def lssAllowed {d : ℕ} (I : Finset (Lattice d)) (A : Lattice d → Set Bool) :
    Set (SeedField d) := {s | ∀ i ∈ I, s i ∈ A i}

theorem lssAllowed_measurable {d : ℕ} (I : Finset (Lattice d)) (A : Lattice d → Set Bool) :
    MeasurableSet (lssAllowed I A) := by
  have h : lssAllowed I A = ⋂ i ∈ I, (fun s : SeedField d => s i) ⁻¹' A i := by
    ext s
    simp [lssAllowed]
  rw [h]
  exact I.measurableSet_biInter fun i _ => (measurable_pi_apply i) (MeasurableSet.of_discrete)

theorem lss_restrict_independent_masks {d : ℕ} (μ : Measure (SeedField d))
    (I J : Finset (Lattice d))
    (h : IndepFun (fun s : SeedField d => fun i : I => s i)
      (fun s : SeedField d => fun j : J => s j) μ) (A B : Lattice d → Set Bool) :
    μ (lssAllowed I A ∩ lssAllowed J B) = μ (lssAllowed I A) * μ (lssAllowed J B) := by
  let X : Set (I → Bool) := {x | ∀ i : I, x i ∈ A i.val}
  let Y : Set (J → Bool) := {y | ∀ j : J, y j ∈ B j.val}
  have hX : MeasurableSet X := by
    have h : X = ⋂ i : I, (fun x : I → Bool => x i) ⁻¹' A i.val := by ext; simp [X]
    rw [h]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (MeasurableSet.of_discrete)
  have hY : MeasurableSet Y := by
    have h : Y = ⋂ j : J, (fun y : J → Bool => y j) ⁻¹' B j.val := by ext; simp [Y]
    rw [h]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (MeasurableSet.of_discrete)
  have ex : (fun s : SeedField d => fun i : I => s i) ⁻¹' X = lssAllowed I A := by
    ext s
    simp [X,lssAllowed]
  have ey : (fun s : SeedField d => fun j : J => s j) ⁻¹' Y = lssAllowed J B := by
    ext s
    simp [Y,lssAllowed]
  have hprod := h.measure_inter_preimage_eq_mul X Y hX hY
  rwa [ex,ey] at hprod

theorem lssAllowed_singleton_true {d : ℕ} (i : Lattice d) :
    lssAllowed {i} (fun _ => {true}) = lssSiteTrue i := by
  ext s
  simp [lssAllowed,lssSiteTrue]

theorem lss_iid_masks {d : ℕ} (ν : Measure (SeedField d))
    (hi : iIndepFun (fun i (s : SeedField d) => s i) ν)
    (I J : Finset (Lattice d)) (hIJ : Disjoint I J) (A B : Lattice d → Set Bool) :
    ν (lssAllowed I A ∩ lssAllowed J B) = ν (lssAllowed I A) * ν (lssAllowed J B) :=
  lss_restrict_independent_masks ν I J
    (hi.indepFun_finset I J hIJ (fun i => measurable_pi_apply i)) A B

theorem lssBernoulliProduct_all_true {d : ℕ} (p : unitInterval) (I : Finset (Lattice d)) :
    lssBernoulliProduct d p (lssAllowed I (fun _ => {true})) = ENNReal.ofReal p.val ^ I.card := by
  have he : lssAllowed I (fun _ => {true}) =
      ⋂ i ∈ I, (fun s : SeedField d => s i) ⁻¹' {true} := by
    ext s
    simp [lssAllowed]
  rw [he,(lssBernoulliProduct_indep d p).measure_inter_preimage_eq_mul I
    (fun _ _ => measurableSet_singleton true)]
  change ∏ i ∈ I, lssBernoulliProduct d p (lssSiteTrue i) = _
  simp [lssBernoulliProduct_true]

def lssPlusNoise {d : ℕ} (xy : SeedField d × SeedField d) : SeedField d :=
  fun i => xy.1 i || xy.2 i

theorem lssPlusNoise_measurable (d : ℕ) : Measurable (@lssPlusNoise d) := by
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun x : Bool × Bool => x.1 || x.2) := Measurable.of_discrete
  have hm₁ : Measurable (fun xy : SeedField d × SeedField d => xy.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hm₂ : Measurable (fun xy : SeedField d × SeedField d => xy.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact h.comp (hm₁.prodMk hm₂)

def lssNoiseCylinder {d : ℕ} (I : Finset (Lattice d)) (b : Lattice d → Bool) :
    Set (SeedField d × SeedField d) := lssPlusNoise ⁻¹' lssCylinder I b

theorem lssNoiseCylinder_measurable {d : ℕ} (I : Finset (Lattice d)) (b : Lattice d → Bool) :
    MeasurableSet (lssNoiseCylinder I b) :=
  lssPlusNoise_measurable d (lssCylinder_measurable I b)

theorem lssNoiseCylinder_noise_section {d : ℕ} (I : Finset (Lattice d))
    (b : Lattice d → Bool) (x : SeedField d) :
    (fun w : SeedField d => (x,w)) ⁻¹' lssNoiseCylinder I b =
      lssAllowed I (fun j => {s | (x j || s) = b j}) := rfl

theorem lssNoiseCylinder_field_section {d : ℕ} (I : Finset (Lattice d))
    (b : Lattice d → Bool) (w : SeedField d) :
    (fun x : SeedField d => (x,w)) ⁻¹' lssNoiseCylinder I b =
      lssAllowed I (fun j => {s | (s || w j) = b j}) := rfl

#print axioms lssBernoulliProduct_true
#print axioms lss_restrict_independent_masks
#print axioms lssBernoulliProduct_all_true
end SIR
