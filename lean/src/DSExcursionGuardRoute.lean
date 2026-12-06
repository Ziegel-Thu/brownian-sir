import DSMacroSuccessorPair

noncomputable section
open Classical Set
namespace SIR

def dsNNComp {d : ℕ} (B : Set (Lattice d)) (a : Lattice d) : Set (Lattice d) :=
  {y | ExternalConnectedIn B a y}

theorem ds_nnComp_subset {d : ℕ} (B : Set (Lattice d)) (a : Lattice d) :
    dsNNComp B a ⊆ B := by
  intro y h
  change ExternalConnectedIn B a y at h
  cases h <;> assumption

theorem ds_nnComp_connected {d : ℕ} {B : Set (Lattice d)} {a x y : Lattice d}
    (hx : x ∈ dsNNComp B a) (hy : y ∈ dsNNComp B a) :
    ExternalConnectedIn B x y := ds_conn_trans (ds_conn_reverse hx) hy

theorem ds_conn_to_star_path {d : ℕ} {C : Set (Lattice d)} {x y : Lattice d}
    (p : ExternalConnectedIn C x y) : DSPathIn DSStarAdjacent C x y := by
  induction p with
  | refl h => exact .refl h
  | step _ he hz ih => exact .step ih (ds_nn_star he) hz

theorem ds_graphRoute_mono_region {α : Type*} {e : α → α → Prop} {V W : Set α}
    {w : α → α → ℕ} (hVW : V ⊆ W)
    {a b : α} {k : ℕ} (hp : DSGraphRoute e V w a k b) :
    DSGraphRoute e W w a k b := by
  induction hp with
  | refl h => exact .refl (hVW h)
  | step _ he hz ih => exact .step ih he (hVW hz)

theorem ds_guard_route_decompose {d : ℕ} {V G : Set (Lattice d)}
    {w : Lattice d → Lattice d → ℕ} {x b y : Lattice d} {k : ℕ}
    (p : DSOpenExcursion ExternalAdjacent V Gᶜ w x k b)
    (he : ExternalAdjacent b y) (hy : y ∈ V) :
    (x = b ∧ k = 0) ∨
      ∃ a ∈ G, DSGraphRoute ExternalAdjacent (V ∩ insert y (insert x (dsNNComp G a)))
        w x (k+w b y) y := by
  have go (n z) (p : DSOpenExcursion ExternalAdjacent V Gᶜ w x n z) :
      (x=z ∧ n=0) ∨
        ∃ a ∈ G, z ∈ dsNNComp G a ∧
          DSGraphRoute ExternalAdjacent (V ∩ insert x (dsNNComp G a)) w x n z := by
    induction p with
    | refl _ _ => exact Or.inl ⟨rfl,rfl⟩
    | @step n z v p he hv hn ih =>
      have hvG : v ∈ G := Classical.not_not.mp hn
      rcases ih with ⟨rfl,rfl⟩ | ⟨a,ha,haz,hp⟩
      · have hx := (ds_open_excursion_start p).1
        exact Or.inr ⟨v,hvG,.refl v hvG,.step (.refl ⟨hx,mem_insert _ _⟩) he
          ⟨hv,mem_insert_of_mem _ (.refl v hvG)⟩⟩
      · have hav : v ∈ dsNNComp G a := ExternalConnectedIn.step haz he hvG
        exact Or.inr ⟨a,ha,hav,.step hp he ⟨hv,mem_insert_of_mem _ hav⟩⟩
  rcases go k b p with h | ⟨a,ha,hb,hp⟩
  · exact Or.inl h
  · have hsub : V ∩ insert x (dsNNComp G a) ⊆ V ∩ insert y (insert x (dsNNComp G a)) :=
      fun _ h => ⟨h.1,mem_insert_of_mem _ h.2⟩
    exact Or.inr ⟨a,ha,.step (ds_graphRoute_mono_region hsub hp) he ⟨hy,mem_insert _ _⟩⟩

#print axioms ds_guard_route_decompose
end SIR
