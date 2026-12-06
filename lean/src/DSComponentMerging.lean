import DSLatticeAnnuli

noncomputable section
open Classical Set
namespace SIR

/-- One statement works for nearest-neighbor paths and for the thicker
adjacency used to separate neighboring geometric islands. -/
inductive DSPathIn {d : ℕ} (e : Lattice d → Lattice d → Prop) (C : Set (Lattice d))
    (x : Lattice d) : Lattice d → Prop
  | refl : x ∈ C → DSPathIn e C x x
  | step {y z} : DSPathIn e C x y → e y z → z ∈ C → DSPathIn e C x z

theorem dsPathIn_end {d : ℕ} {e : Lattice d → Lattice d → Prop} {C : Set (Lattice d)}
    {x y : Lattice d} (h : DSPathIn e C x y) : y ∈ C := by
  cases h with
  | refl hx => exact hx
  | step _ _ hz => exact hz

theorem dsPathIn_trans {d : ℕ} {e : Lattice d → Lattice d → Prop} {C : Set (Lattice d)}
    {x y z : Lattice d} (hxy : DSPathIn e C x y) (hyz : DSPathIn e C y z) :
    DSPathIn e C x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ ha hz ih => exact .step ih ha hz

theorem dsPathIn_start {d : ℕ} {e : Lattice d → Lattice d → Prop} {C : Set (Lattice d)}
    {x y : Lattice d} (h : DSPathIn e C x y) : x ∈ C := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem dsPathIn_symm {d : ℕ} {e : Lattice d → Lattice d → Prop} {C : Set (Lattice d)}
    (he : Symmetric e) {x y : Lattice d} (h : DSPathIn e C x y) : DSPathIn e C y x := by
  induction h with
  | refl hx => exact .refl hx
  | step hy ha hz ih =>
    exact dsPathIn_trans (.step (.refl hz) (he ha) (dsPathIn_end hy)) ih

variable {d : ℕ} {I : Type*}
  (e : Lattice d → Lattice d → Prop) (a D M : ℕ)
  (O : Set (Lattice d)) (P : I → Set (Lattice d))

/-- A walk starting in a new island never switches to a different island
through a small pre-existing component. The certificate records its last
new point and the trailing old path, not just a bound on its endpoints. -/
theorem dsPathIn_attached_island
    (hedge : ∀ x y, e x y → dsL1 x y ≤ a)
    (hold : ∀ x y, DSPathIn e O x y → dsL1 x y ≤ M)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, M + 2*a < dsL1 x y)
    (i : I) {x y : Lattice d} (hx : x ∈ P i) (h : DSPathIn e (O ∪ ⋃ i, P i) x y) :
    y ∈ P i ∨ ∃ z ∈ P i, ∃ w, e z w ∧ DSPathIn e O w y := by
  induction h with
  | refl _ => exact Or.inl hx
  | @step y v hy hv hvMem ih =>
    rcases hvMem with hvO | hvP
    · rcases ih with hyP | ⟨z,hz,w,hzw,hwy⟩
      · exact Or.inr ⟨y,hyP,v,hv,.refl hvO⟩
      · exact Or.inr ⟨z,hz,w,hzw,.step hwy hv hvO⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hvP
      have heq : i = j := by
        by_contra hne
        rcases ih with hyP | ⟨z,hz,w,hzw,hwy⟩
        · have hA := hedge y v hv
          have hB := hsep i j hne y hyP v hj
          omega
        · have hA := hedge z w hzw
          have hB := hold w y hwy
          have hC := hedge y v hv
          have hD := hsep i j hne z hz v hj
          have hE := ds_l1_triangle z w v
          have hF := ds_l1_triangle w y v
          omega
      subst j
      exact Or.inl hj

theorem dsPathIn_old_or_touches
    {x y : Lattice d} (h : DSPathIn e (O ∪ ⋃ i, P i) x y) :
    DSPathIn e O x y ∨ ∃ i z, z ∈ P i ∧ DSPathIn e (O ∪ ⋃ i, P i) x z := by
  induction h with
  | refl hx =>
    rcases hx with hx | hx
    · exact Or.inl (.refl hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inr ⟨i,x,hi,.refl (Or.inr (mem_iUnion.mpr ⟨i,hi⟩))⟩
  | @step y z hxy hz hMem ih =>
    rcases ih with hOld | hHit
    · rcases hMem with hzO | hzP
      · exact Or.inl (.step hOld hz hzO)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hzP
        exact Or.inr ⟨i,z,hi,.step hxy hz (Or.inr hzP)⟩
    · exact Or.inr hHit

theorem dsPathIn_merged_diameter
    (hsym : Symmetric e) (hedge : ∀ x y, e x y → dsL1 x y ≤ a)
    (hold : ∀ x y, DSPathIn e O x y → dsL1 x y ≤ M)
    (hisland : ∀ i x y, x ∈ P i → y ∈ P i → dsL1 x y ≤ D)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, M + 2*a < dsL1 x y)
    {x y : Lattice d} (h : DSPathIn e (O ∪ ⋃ i, P i) x y) :
    dsL1 x y ≤ D + 2*(M+a) := by
  rcases dsPathIn_old_or_touches e O P h with ho | ⟨i,z,hz,hxz⟩
  · have hh := hold x y ho
    omega
  have hzx := dsPathIn_symm hsym hxz
  have hzy := dsPathIn_trans hzx h
  have hnear (v : Lattice d) (hv : DSPathIn e (O ∪ ⋃ i, P i) z v) :
      ∃ w ∈ P i, dsL1 w v ≤ M+a := by
    rcases dsPathIn_attached_island e a M O P hedge hold hsep i hz hv
      with hP | ⟨z',hz',w,hzw,hwv⟩
    · exact ⟨v,hP,by simp [ds_l1_self]⟩
    · refine ⟨z',hz',?_⟩
      have hA := hedge _ _ hzw
      have hB := hold _ _ hwv
      have hC := ds_l1_triangle z' w v
      omega
  obtain ⟨p,hp,hpx⟩ := hnear x hzx
  obtain ⟨q,hq,hqy⟩ := hnear y hzy
  have hD := hisland i p q hp hq
  have hA := ds_l1_triangle x p y
  have hB := ds_l1_triangle p q y
  rw [ds_l1_comm x p] at hA
  omega

#print axioms dsPathIn_merged_diameter
end SIR
