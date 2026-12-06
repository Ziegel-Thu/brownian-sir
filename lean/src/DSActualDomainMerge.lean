import DSMacroRaceCapture

noncomputable section
open Classical Set
namespace SIR

theorem ds_nnComp_transports_subset {d : ℕ} {A V : Set (Lattice d)} (hA : A ⊆ V)
    (hconn : ∀ x ∈ A, ∀ y ∈ A, ExternalConnectedIn A x y)
    {a x : Lattice d} (hxA : x ∈ A) (hx : x ∈ dsNNComp V a) :
    A ⊆ dsNNComp V a := by
  intro y hy
  exact ds_conn_trans hx (ds_conn_mono hA (hconn x hxA y hy))

theorem ds_nnComp_closed {d : ℕ} {V : Set (Lattice d)} {a x y : Lattice d}
    (hx : x ∈ dsNNComp V a) (hy : y ∈ V) (he : ExternalAdjacent x y) :
    y ∈ dsNNComp V a := ExternalConnectedIn.step hx he hy

theorem ds_nnComp_connected_in_self {d : ℕ} {V : Set (Lattice d)} {a x y : Lattice d}
    (hx : x ∈ dsNNComp V a) (hy : y ∈ dsNNComp V a) :
    ExternalConnectedIn (dsNNComp V a) x y := by
  have main (v) (p : ExternalConnectedIn V a v) : ExternalConnectedIn (dsNNComp V a) a v := by
    induction p with
    | refl ha => exact .refl a (.refl a ha)
    | step p he hz ih => exact .step ih he (ExternalConnectedIn.step p he hz)
  exact ds_conn_trans (ds_conn_reverse (main x hx)) (main y hy)

theorem ds_nnComp_eq_of_adjacent {d : ℕ} {V : Set (Lattice d)} {a b x y : Lattice d}
    (hx : x ∈ dsNNComp V a) (hy : y ∈ dsNNComp V b) (he : ExternalAdjacent x y) :
    dsNNComp V a = dsNNComp V b := by
  have hxy : ExternalConnectedIn V x y :=
    .step (.refl x (ds_nnComp_subset _ _ hx)) he (ds_nnComp_subset _ _ hy)
  have hab := ds_conn_trans hx (ds_conn_trans hxy (ds_conn_reverse hy))
  ext z
  exact ⟨ds_conn_trans (ds_conn_reverse hab),ds_conn_trans hab⟩

/-- An actual merged NN component avoiding every new cube is exactly one
old patch, not a subset or an unverified union of old patches. -/
theorem ds_merged_component_without_new {d : ℕ} {I J : Type*}
    (D : I → Set (Lattice d)) (P : J → Set (Lattice d))
    (hconn : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ExternalConnectedIn (D i) x y)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D j, ∀ y ∈ D i, ¬ ExternalAdjacent x y)
    {a : Lattice d} (ha : a ∈ (⋃ i,D i) ∪ ⋃ j,P j)
    (hNo : ∀ j, Disjoint (dsNNComp ((⋃ i,D i) ∪ ⋃ j,P j) a) (P j)) :
    ∃ i, dsNNComp ((⋃ i,D i) ∪ ⋃ j,P j) a = D i := by
  let V := (⋃ i,D i) ∪ ⋃ j,P j
  have haC : a ∈ dsNNComp V a := .refl a ha
  have haD : a ∈ ⋃ i,D i := by
    rcases ha with h | h
    · exact h
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (hNo j) haC hj).elim
  obtain ⟨i,hi⟩ := mem_iUnion.mp haD
  have hsub : D i ⊆ V := fun _ h => Or.inl (mem_iUnion.mpr ⟨i,h⟩)
  refine ⟨i,Subset.antisymm ?_ (ds_nnComp_transports_subset hsub (hconn i) hi haC)⟩
  intro x hx
  change ExternalConnectedIn V a x at hx
  induction hx with
  | refl _ => exact hi
  | @step y z p he hz ih =>
    rcases hz with hz | hz
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      by_cases hij : i = j
      · rwa [hij]
      · exact (hsep j i (Ne.symm hij) y ih z hj he).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact (disjoint_left.mp (hNo j) (ExternalConnectedIn.step p he (Or.inr hz)) hj).elim

/-- Two separated fresh cubes cannot be in the same merged component
even after old outer domains are kept in their entirety. -/
theorem ds_merged_component_at_most_one_new {d : ℕ} {I J : Type*}
    (D : I → Set (Lattice d)) (P : J → Set (Lattice d))
    (M : ℕ)
    (hOld : ∀ x y, DSPathIn ExternalAdjacent (⋃ i,D i) x y → dsL1 x y ≤ M)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, M+2 < dsL1 x y)
    {a x y : Lattice d} {i j : J}
    (hx : x ∈ dsNNComp ((⋃ i,D i) ∪ ⋃ j,P j) a) (hxi : x ∈ P i)
    (hy : y ∈ dsNNComp ((⋃ i,D i) ∪ ⋃ j,P j) a) (hyj : y ∈ P j) :
    i = j := by
  have convert (x y : Lattice d) {V : Set (Lattice d)} (p : ExternalConnectedIn V x y) :
      DSPathIn ExternalAdjacent V x y := by
    induction p with
    | refl h => exact .refl h
    | step _ he hz ih => exact .step ih he hz
  have hxy := convert x y (ds_nnComp_connected hx hy)
  have hedge : ∀ x y, ExternalAdjacent (d:=d) x y → dsL1 x y ≤ 1 :=
    fun _ _ he => (ds_adjacent_l1 he).le
  by_contra hn
  rcases dsPathIn_attached_island ExternalAdjacent 1 M (⋃ i,D i) P hedge hOld hsep i hxi hxy
    with h | ⟨v,hv,w,he,hw⟩
  · have hh := hsep i j hn y h y hyj
    simp [ds_l1_self] at hh
  · have h1 := hsep i j hn v hv y hyj
    have h2 := hOld w y hw
    have h3 := ds_l1_triangle v w y
    rw [ds_adjacent_l1 he] at h3
    omega

#print axioms ds_merged_component_without_new
#print axioms ds_merged_component_at_most_one_new
end SIR
