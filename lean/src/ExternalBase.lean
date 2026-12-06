import ModelBase

/-! Original R1 §2 interface through the statement of ExternalLSS.
Dauvergne–Sly remains an external axiom. The LSS proof is in LSSProof. -/


noncomputable section
open MeasureTheory ProbabilityTheory

namespace SIR
attribute [local instance] Classical.propDecidable

/-- Boolean coordinates carry the product sigma algebra. -/
abbrev SeedField (d : ℕ) := Lattice d → Bool

def seedSet {d : ℕ} (s : SeedField d) : Set (Lattice d) :=
  {z | s z = true}

/-- Independent Bernoulli(p) sites, including the probability-law requirement. -/
def BernoulliSites (d : ℕ) (p : ℝ) (ν : Measure (SeedField d)) : Prop :=
  IsProbabilityMeasure ν ∧ 0 ≤ p ∧ p ≤ 1 ∧
    iIndepFun (fun z (s : SeedField d) => s z) ν ∧
    ∀ z, ν {s | s z = true} = ENNReal.ofReal p

/-- Stochastic domination means an actual monotone coupling. The first marginal
is the seed law, the second an independent Bernoulli law; this does not assume
independence of the original seeds. -/
def BernoulliDominated (d : ℕ) (μ : Measure (SeedField d)) (p : ℝ) : Prop :=
  ∃ (ν : Measure (SeedField d))
    (π : Measure (SeedField d × SeedField d)),
    BernoulliSites d p ν ∧ IsProbabilityMeasure π ∧
    Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
    ∀ᵐ st ∂π, seedSet st.1 ⊆ seedSet st.2

/-- Sup-norm separation strictly larger than k, with k and d explicit. -/
def ExternalSeparated (d k : ℕ) (A B : Set (Lattice d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∃ j : Fin d, (k : ℤ) < |x j - y j|

/-- Independence of the complete coordinate vectors on separated sets (hence
of their generated sigma algebras), not merely pairwise independence. -/
def KDependent (d k : ℕ) (μ : Measure (SeedField d)) : Prop :=
  ∀ A B : Set (Lattice d), ExternalSeparated d k A B →
    IndepFun (fun s : SeedField d => fun z : A => s z)
      (fun s : SeedField d => fun z : B => s z) μ

def MarginalBound (d : ℕ) (μ : Measure (SeedField d)) (ε : ℝ) : Prop :=
  ∀ z, μ {s | s z = true} ≤ ENNReal.ofReal ε

/-- Undirected nearest-neighbour adjacency, written in the orientation used by
SSP. This definition is deliberately independent of `SSPAdjacent`. -/
def ExternalAdjacent {d : ℕ} (x y : Lattice d) : Prop :=
  ∃ i : Fin d, (y i = x i + 1 ∨ y i = x i - 1) ∧
    ∀ j, j ≠ i → y j = x j

/-- Paths stay in C. The explicit path relation avoids choosing an ambient
component whose paths could leave C. -/
inductive ExternalConnectedIn {d : ℕ} (C : Set (Lattice d)) :
    Lattice d → Lattice d → Prop
  | refl (x) : x ∈ C → ExternalConnectedIn C x x
  | step {x y z} : ExternalConnectedIn C x y →
      ExternalAdjacent y z → z ∈ C → ExternalConnectedIn C x z

def FiniteNNComponents {d : ℕ} (C : Set (Lattice d)) : Prop :=
  ∀ x ∈ C, {y | ExternalConnectedIn C x y}.Finite

/-- Raw SSP input, independent of downstream modules. `blue x` is permanent
colour, and `time x = none` means never occupied. The edge clocks below are
only constrained on nearest-neighbour pairs. -/
structure ExternalSSPInput (d : ℕ) where
  seeds : Set (Lattice d)
  r : ℝ
  ξ : ℝ
  R : Lattice d → Lattice d → ℝ
  B : Lattice d → Lattice d → ℝ
  time : Lattice d → Option ℝ
  blue : Lattice d → Prop
  causal : Lattice d → Lattice d → Prop

def ExternalSSPInput.delay {d} (h : ExternalSSPInput d) (x y : Lattice d) : ℝ :=
  if h.blue x then h.B x y else h.R x y

def ExternalSSPInput.blueProposal {d} (h : ExternalSSPInput d)
    (x y : Lattice d) : Prop := h.blue x ∧ h.B x y = h.ξ

def ExternalSSPInput.arrives {d} (h : ExternalSSPInput d)
    (x y : Lattice d) (t : ℝ) : Prop :=
  ExternalAdjacent x y ∧ ∃ s, h.time x = some s ∧ t = s + h.delay x y

def ExternalSSPInput.everBlue {d} (h : ExternalSSPInput d) : Set (Lattice d) :=
  {x | (∃ t, h.time x = some t) ∧ h.blue x}

/-- Mathematical contract for the external SSP input: dormant seeds, origin
root, first-arrival occupation, blue-winning ties, short blue clocks producing
red, acyclic simultaneous arrivals, and finite speed. The normalized clock
parameter is exactly ξ/r = κ; no monotonicity in that parameter is assumed.

Future bridge obligation (NOT an axiom): translate every downstream finite-speed
`SSP d` into these raw fields, prove this predicate using its dynamics, and
identify its ever-blue set. R/B need values off edges, which may be set to zero.
The definitions intentionally match the current SSP/DetSSP conventions. -/
def ExternalSSPAdmissible {d} (κ : ℝ) (S : Set (Lattice d))
    (h : ExternalSSPInput d) : Prop :=
  h.seeds = S ∧ 0 < h.r ∧ h.r < h.ξ ∧ κ = h.ξ / h.r ∧
  (∀ x y, ExternalAdjacent x y →
    0 ≤ h.R x y ∧ h.R x y ≤ h.r ∧ 0 ≤ h.B x y ∧ h.B x y ≤ h.ξ) ∧
  (∀ x t, h.time x = some t → 0 ≤ t) ∧
  h.time 0 = some 0 ∧ (h.blue 0 ↔ (0 : Lattice d) ∈ S) ∧
  (∀ x y t, h.arrives x y t → ∃ u, h.time y = some u ∧ u ≤ t) ∧
  (∀ y t, y ≠ 0 → h.time y = some t → ∃ x, h.arrives x y t) ∧
  (∀ y t, y ≠ 0 → h.time y = some t →
    (h.blue y ↔ y ∈ S ∨ ∃ x, h.arrives x y t ∧ h.blueProposal x y)) ∧
  WellFounded h.causal ∧
  (∀ x y t, y ≠ 0 → h.time y = some t → h.time x = some t →
    h.arrives x y t → h.causal x y) ∧
  (∀ T : ℝ, {x | ∃ t, h.time x = some t ∧ t ≤ T}.Finite)

/-- Seed-only encapsulation package from Dauvergne--Sly, *The SIR Model in a
Moving Population: Propagation of Infection and Herd Immunity*, CPAM 79 (2026),
2375--2429, doi:10.1002/cpa.70054; arXiv:2209.06037. R1 §2 uses the
encapsulation theorem and sparse-seed estimates, with their stated d≥2 extension.
The event and enclosing region depend ONLY on the seed configuration, not on
SSP clocks or on any extra randomness. All constants remain explicit fields. -/
structure ExternalEncapsulation (d : ℕ) where
  kappa : ℝ
  threshold : ℝ
  constant : ℝ
  kappa_gt_one : 1 < kappa
  threshold_pos : 0 < threshold
  threshold_le_one : threshold ≤ 1
  constant_pos : 0 < constant
  event : Set (SeedField d)
  event_measurable : MeasurableSet event
  region : SeedField d → Set (Lattice d)
  finite_components : ∀ s ∈ event, FiniteNNComponents (region s)
  blue_contained : ∀ s ∈ event, ∀ h : ExternalSSPInput d,
    ExternalSSPAdmissible kappa (seedSet s) h → h.everBlue ⊆ region s
  probability_lower : ∀ (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (p : ℝ), 0 ≤ p → p ≤ threshold → BernoulliDominated d μ p →
    ENNReal.ofReal (1 - constant * p) ≤ μ event

/-- The original external statement, retained independently for the composition checks. -/
abbrev DSOriginalStatement : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d), Nonempty (ExternalEncapsulation d)

/-- LSS domination package, with dimension and range explicit. `small` is the
quantified right-limit f(ε)→0 as ε↓0 (also controlling ε=0); it supplies a
positive closed tolerance interval, useful without filter manipulations.
Source: Liggett--Schonmann--Stacey, *Domination by product measures*, Ann.
Probab. 25 (1997), 71--95, doi:10.1214/aop/1024404279; R1 §2. -/
structure ExternalLSS (d k : ℕ) where
  f : ℝ → ℝ
  nonneg : ∀ ε, 0 ≤ ε → 0 ≤ f ε
  le_one : ∀ ε, 0 ≤ ε → f ε ≤ 1
  small : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → f ε ≤ η
  domination : ∀ (μ : Measure (SeedField d)) [IsProbabilityMeasure μ]
    (ε : ℝ), 0 ≤ ε → KDependent d k μ → MarginalBound d μ ε →
    BernoulliDominated d μ (f ε)

end SIR
