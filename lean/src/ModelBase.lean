import SIRMathlib

/-! Shared path/configuration and geometry definitions; moved verbatim from Defs. -/
noncomputable section
open MeasureTheory

namespace SIR

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Path (d : ℕ) := C(ℝ, Point d)
abbrev Label := ℕ
abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- Planned continuous motion on all real times with locally finite two-sided marks.
The Poisson rate and independence are law-level obligations, not properties of one path. -/
structure MarkedPath (d : ℕ) where
  path : Path d
  recoveryMarks : Set ℝ
  locallyFinite : ∀ a b : ℝ, (recoveryMarks ∩ Set.Icc a b).Finite

/-- Label 0 is the added particle; labels n+1 enumerate the PPP population.
`some t` records an infection/removal at physical time t; `none` means that
no such event is recorded. In a complete history it means never infected/removed.
In the public stopped-history encoding, it may instead be an event not recorded
after causal stopping on the infinite-infection branch. See Defs and
DStatementRepair for the precise law and the finite-branch completeness theorem.
Enumeration, nonnegative times, and consistency are law-level obligations. -/
structure Config (d : ℕ) where
  particles : Label → MarkedPath d
  infectedAt : Label → Option ℝ
  removedAt : Label → Option ℝ

/-- Coordinate sigma algebra: motion evaluations, infection/removal times, and
mark-membership events. No epidemic construction or measurability theorem is claimed. -/
instance configMeasurableSpace (d : ℕ) : MeasurableSpace (Config d) :=
  (⨆ i : Label, ⨆ t : ℝ,
    MeasurableSpace.comap (fun ω : Config d => (ω.particles i).path t) (borel (Point d))) ⊔
  (⨆ i : Label, MeasurableSpace.comap
    (fun ω : Config d => (ω.infectedAt i).elim ((0 : ℝ), (0 : ℕ)) (fun t => (t, 1)))
    inferInstance) ⊔
  (⨆ i : Label, MeasurableSpace.comap
    (fun ω : Config d => (ω.removedAt i).elim ((0 : ℝ), (0 : ℕ)) (fun t => (t, 1)))
    inferInstance) ⊔
  MeasurableSpace.generateFrom
    {s | ∃ (i : Label) (t : ℝ), s = {ω | t ∈ (ω.particles i).recoveryMarks}}

/-- Distinct labels infected at some finite physical time. -/
def infectedLabels {d : ℕ} (ω : Config d) : Set Label :=
  {i | ∃ t : ℝ, ω.infectedAt i = some t}

/-- Survival means infinitely many distinct ever-infected labels (R1 §1). -/
def Surv {d : ℕ} : Set (Config d) := {ω | (infectedLabels ω).Infinite}

/-- Half-open base cell, for unique ownership when L>0. -/
def Bz {d : ℕ} (L : ℝ) (z : Lattice d) : Set (Point d) :=
  {x | ∀ j, x j ∈ Set.Ico (L * (z j : ℝ) - L / 2) (L * (z j : ℝ) + L / 2)}

/-- Closed cell; agrees with the closure of Bz for L>0. -/
def Qz {d : ℕ} (L : ℝ) (z : Lattice d) : Set (Point d) :=
  {x | ∀ j, x j ∈ Set.Icc (L * (z j : ℝ) - L / 2) (L * (z j : ℝ) + L / 2)}

def Kz {d : ℕ} (L : ℝ) (z : Lattice d) : Set (Point d) :=
  {x | ∀ j, x j ∈ Set.Icc (L * (z j : ℝ) - L / 4) (L * (z j : ℝ) + L / 4)}

/-- Euclidean radius-one halo: Point d carries its genuine Euclidean metric. -/
def Hz {d : ℕ} (L : ℝ) (z : Lattice d) : Set (Point d) :=
  {x | Metric.infDist x (Qz L z) ≤ 1}

/-- Sup-distance to a closed box is coordinatewise distance to its intervals.
For aL≥0 and L>0, this is exactly dist∞(x,Qz)≤aL; no Euclidean infDist is used.
The nonnegative-radius guard also handles d=0 and negative radius correctly. -/
def Ucal {d : ℕ} (a L : ℝ) (x : Point d) : Set (Lattice d) :=
  {z | 0 ≤ a * L ∧ ∀ j,
    x j ∈ Set.Icc (L * (z j : ℝ) - L / 2 - a * L)
      (L * (z j : ℝ) + L / 2 + a * L)}

def Ux {d : ℕ} (a L : ℝ) (x : Point d) : Set (Point d) :=
  ⋃ z ∈ Ucal a L x, Qz L z

def xi (a L : ℝ) : ℝ := a * L ^ 2


end SIR
