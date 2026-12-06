import DSSeedCarving

noncomputable section
open Classical Set MeasureTheory
namespace SIR
 
theorem ds_measurable_const {X : Type*} [MeasurableSpace X] (P : Prop) : MeasurableSet {x : X | P} := by
  by_cases hp : P <;> simp [hp]

theorem ds_conn_mono {d : ℕ} {C D : Set (Lattice d)} (h : C ⊆ D)
    {x y : Lattice d} (hc : ExternalConnectedIn C x y) : ExternalConnectedIn D x y := by
  induction hc with
  | refl hx => exact .refl _ (h hx)
  | step _ ha hz ih => exact .step ih ha (h hz)

def dsFill {d : ℕ} (C : Set (Lattice d)) : Set (Lattice d) :=
  C ∪ {x | {y | ExternalConnectedIn Cᶜ x y}.Finite}

theorem ds_fill_mono {d : ℕ} {C D : Set (Lattice d)} (h : C ⊆ D) :
    dsFill C ⊆ dsFill D := by
  rintro x (hx | hf)
  · exact Or.inl (h hx)
  · exact Or.inr (hf.subset (fun _ hy => ds_conn_mono (compl_subset_compl.mpr h) hy))

theorem ds_finite_components_mono {d : ℕ} {C D : Set (Lattice d)}
    (h : C ⊆ D) (hD : FiniteNNComponents D) : FiniteNNComponents C :=
  fun x hx => (hD x (h hx)).subset (fun _ hy => ds_conn_mono h hy)

def DSMeasurableField {d : ℕ} (F : SeedField d → Set (Lattice d)) : Prop :=
  ∀ x, MeasurableSet {s | x ∈ F s}

theorem ds_engulf_measurable {d : ℕ} (N : ℕ → Lattice d → Finset (Lattice d))
    (A : ℕ → Lattice d → Set (Lattice d)) :
    DSMeasurableField (fun s => dsEngulf N A (seedSet s)) := by
  intro y
  have h : {s : SeedField d | y ∈ dsEngulf N A (seedSet s)} =
      ⋃ n : ℕ, ⋃ x : Lattice d, {s | x ∈ dsLayer N (seedSet s) n} ∩
        {s | y ∈ A n x} := by
    ext s
    simp [dsEngulf]
  rw [h]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun x =>
    (ds_layer_measurable N n x).inter (ds_measurable_const _)

def dsConnLen {d : ℕ} (C : Set (Lattice d)) (x : Lattice d) :
    ℕ → Lattice d → Prop
  | 0,y => x = y ∧ x ∈ C
  | n+1,z => ∃ y, dsConnLen C x n y ∧ ExternalAdjacent y z ∧ z ∈ C

theorem ds_connLen_iff {d : ℕ} (C : Set (Lattice d)) (x y : Lattice d) :
    ExternalConnectedIn C x y ↔ ∃ n, dsConnLen C x n y := by
  constructor
  · intro h
    induction h with
    | refl hx => exact ⟨0,rfl,hx⟩
    | step _ h1 h2 ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,hn,h1,h2⟩
  · rintro ⟨n,hn⟩
    induction n generalizing y with
    | zero =>
      obtain ⟨rfl,hx⟩ := hn
      exact .refl _ hx
    | succ n ih =>
      obtain ⟨a,ha,hp,hq⟩ := hn
      exact .step (ih _ ha) hp hq

theorem ds_connLen_measurable {d : ℕ} {F : SeedField d → Set (Lattice d)} (hF : DSMeasurableField F)
    (x : Lattice d) (n : ℕ) (y : Lattice d) :
    MeasurableSet {s | dsConnLen (F s) x n y} := by
  induction n generalizing y with
  | zero =>
    change MeasurableSet ({s | x = y} ∩ {s | x ∈ F s})
    exact (ds_measurable_const _).inter (hF x)
  | succ n ih =>
    have h : {s | dsConnLen (F s) x (n+1) y} =
        ⋃ z : Lattice d, {s | dsConnLen (F s) x n z} ∩
          ({s | ExternalAdjacent z y} ∩ {s | y ∈ F s}) := by
      ext s
      simp [dsConnLen]
    rw [h]
    exact MeasurableSet.iUnion fun z =>
      (ih z).inter ((ds_measurable_const _).inter (hF y))

theorem ds_conn_measurable {d : ℕ} {F : SeedField d → Set (Lattice d)} (hF : DSMeasurableField F)
    (x y : Lattice d) : MeasurableSet {s | ExternalConnectedIn (F s) x y} := by
  rw [show {s | ExternalConnectedIn (F s) x y} = ⋃ n, {s | dsConnLen (F s) x n y} by
    ext s; simp [ds_connLen_iff]]
  exact MeasurableSet.iUnion fun n => ds_connLen_measurable hF x n y

theorem ds_component_finite_measurable {d : ℕ} {F : SeedField d → Set (Lattice d)}
    (hF : DSMeasurableField F) (x : Lattice d) :
    MeasurableSet {s | {y | ExternalConnectedIn (F s) x y}.Finite} := by
  have h : {s | {y | ExternalConnectedIn (F s) x y}.Finite} =
      ⋃ t : Finset (Lattice d), ⋂ y : Lattice d, {s | ExternalConnectedIn (F s) x y → y ∈ t} := by
    ext s
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
    constructor
    · intro hf
      exact ⟨hf.toFinset,fun y hy => hf.mem_toFinset.mpr hy⟩
    · rintro ⟨t,ht⟩
      exact t.finite_toSet.subset (fun y hy => ht y hy)
  rw [h]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun y =>
    (ds_conn_measurable hF x y).imp (ds_measurable_const _)

theorem ds_fill_measurable {d : ℕ} {F : SeedField d → Set (Lattice d)} (hF : DSMeasurableField F) :
    DSMeasurableField (fun s => dsFill (F s)) :=
  fun x => (hF x).union (ds_component_finite_measurable (fun y => (hF y).compl) x)

theorem ds_finite_components_measurable {d : ℕ} {F : SeedField d → Set (Lattice d)}
    (hF : DSMeasurableField F) : MeasurableSet {s | FiniteNNComponents (F s)} := by
  rw [show {s | FiniteNNComponents (F s)} = ⋂ x : Lattice d,
      {s | x ∈ F s → {y | ExternalConnectedIn (F s) x y}.Finite} by
    ext s; simp [FiniteNNComponents]]
  exact MeasurableSet.iInter fun x => (hF x).imp (ds_component_finite_measurable hF x)

#print axioms ds_fill_mono
#print axioms ds_fill_measurable
#print axioms ds_finite_components_measurable
end SIR
