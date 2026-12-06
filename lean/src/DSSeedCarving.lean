import DSDecomposition

noncomputable section
open Classical Set MeasureTheory
namespace SIR

/-- The first annulus excludes its center; a surviving point at level n+1
has a witness in the prescribed finite annulus at level n. -/
def dsResidual {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) : ℕ → Set (Lattice d)
  | 0 => S
  | n+1 => {x | x ∈ dsResidual N S n ∧ ∃ y ∈ N n x, y ∈ dsResidual N S n}

def dsLayer {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (n : ℕ) : Set (Lattice d) :=
  dsResidual N S n \ dsResidual N S (n+1)

def DSAllCarved {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d)) (S : Set (Lattice d)) : Prop :=
  ∀ x ∈ S, ∃ n, x ∉ dsResidual N S n

def dsEngulf {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (S : Set (Lattice d)) : Set (Lattice d) :=
  {y | ∃ n x, x ∈ dsLayer N S n ∧ y ∈ A n x}

theorem ds_residual_monotone {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    {S T : Set (Lattice d)} (hST : S ⊆ T) (n : ℕ) : dsResidual N S n ⊆ dsResidual N T n := by
  induction n with
  | zero => exact hST
  | succ n ih =>
    rintro x ⟨hx,y,hy,hyR⟩
    exact ⟨ih hx,y,hy,ih hyR⟩

theorem ds_residual_decreasing {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (n : ℕ) : dsResidual N S (n+1) ⊆ dsResidual N S n :=
  fun _ hx => hx.1

theorem ds_residual_antitone {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) : Antitone (dsResidual N S) :=
  antitone_nat_of_succ_le (ds_residual_decreasing N S)

theorem ds_allCarved_downward {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    {S T : Set (Lattice d)} (hST : S ⊆ T) (hT : DSAllCarved N T) :
    DSAllCarved N S :=
  fun x hx => (hT x (hST hx)).imp fun n hn h => hn (ds_residual_monotone N hST n h)

theorem ds_layer_first_exits {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (S : Set (Lattice d)) (h : DSAllCarved N S) (x : Lattice d) (hx : x ∈ S) :
    ∃ n, x ∈ dsLayer N S n := by
  have he := h x hx
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro hh
    have hbad := Nat.find_spec he
    rw [hh] at hbad
    exact hbad hx)
  refine ⟨n,?_,?_⟩
  · by_contra hh
    exact (Nat.find_min he (by omega)) hh
  · have hbad := Nat.find_spec he
    rw [hn] at hbad
    exact hbad

theorem ds_engulf_monotone_of_carved {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) (hA : ∀ x, Monotone (fun n => A n x))
    {S T : Set (Lattice d)} (hST : S ⊆ T) (hT : DSAllCarved N T) :
    dsEngulf N A S ⊆ dsEngulf N A T := by
  rintro y ⟨n,x,⟨hxn,_⟩,hy⟩
  have hnT := ds_residual_monotone N hST n hxn
  have hxT : x ∈ T := ds_residual_antitone N T (Nat.zero_le n) hnT
  obtain ⟨m,hm⟩ := ds_layer_first_exits N T hT x hxT
  have hnm : n ≤ m := by
    by_contra! h
    exact hm.2 (ds_residual_antitone N T h hnT)
  exact ⟨m,x,hm,hA x hnm hy⟩

theorem ds_residual_measurable {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d) : MeasurableSet {s : SeedField d | x ∈ dsResidual N (seedSet s) n} := by
  induction n generalizing x with
  | zero =>
    change MeasurableSet ((fun s : SeedField d => s x) ⁻¹' {true})
    exact (measurable_pi_apply x) (measurableSet_singleton true)
  | succ n ih =>
    have he : {s : SeedField d | x ∈ dsResidual N (seedSet s) (n+1)} =
        {s | x ∈ dsResidual N (seedSet s) n} ∩
          ⋃ y ∈ N n x, {s | y ∈ dsResidual N (seedSet s) n} := by
      ext s
      simp [dsResidual]
    rw [he]
    exact (ih x).inter ((N n x).measurableSet_biUnion (fun y _ => ih y))

theorem ds_layer_measurable {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (n : ℕ) (x : Lattice d) : MeasurableSet {s : SeedField d | x ∈ dsLayer N (seedSet s) n} :=
  (ds_residual_measurable N n x).diff (ds_residual_measurable N (n+1) x)

theorem ds_allCarved_measurable {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d)) :
    MeasurableSet {s : SeedField d | DSAllCarved N (seedSet s)} := by
  have h : {s : SeedField d | DSAllCarved N (seedSet s)} =
      ⋂ x : Lattice d, ⋃ n : ℕ, {s | x ∉ dsResidual N (seedSet s) n} := by
    ext s
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion,DSAllCarved]
    constructor
    · intro hs x
      by_cases hx : x ∈ seedSet s
      · exact hs x hx
      · exact ⟨0,hx⟩
    · intro hs x _
      exact hs x
  rw [h]
  exact MeasurableSet.iInter fun x => MeasurableSet.iUnion fun n => (ds_residual_measurable N n x).compl

#print axioms ds_engulf_monotone_of_carved
#print axioms ds_allCarved_measurable
end SIR
