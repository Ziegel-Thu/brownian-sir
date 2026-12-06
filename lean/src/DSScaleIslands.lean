import DSComponentMerging

noncomputable section
open Classical Set
namespace SIR

def dsBall {d : ℕ} (r : ℕ) (x : Lattice d) : Set (Lattice d) :=
  {y | dsL1 x y ≤ r}

def dsCloud {d : ℕ} (L : Set (Lattice d)) (b : ℕ) : Set (Lattice d) :=
  ⋃ y ∈ L, dsBall b y

def dsIsland {d : ℕ} (L : Set (Lattice d)) (a b : ℕ) (x : Lattice d) : Set (Lattice d) :=
  dsCloud (L ∩ dsBall a x) b

theorem ds_layer_gap {d : ℕ} (u : ℕ → ℕ) (S : Set (Lattice d)) (n : ℕ)
    {x y : Lattice d}
    (hx : x ∈ dsLayer (dsLatticeAnnuli u) S n)
    (hy : y ∈ dsLayer (dsLatticeAnnuli u) S n) :
    dsL1 x y ≤ 2*dsRadiusBudget u n ∨ u n < dsL1 x y := by
  by_contra! he
  exact hx.2 ⟨hx.1, y, (ds_latticeAnnuli_mem _ _ _ _).mpr ⟨he.1,he.2⟩, hy.1⟩

variable {d : ℕ} (L : Set (Lattice d)) (a u b : ℕ)
  (hgap : ∀ x ∈ L, ∀ y ∈ L, dsL1 x y ≤ a ∨ u < dsL1 x y)
  (hs : 2*a ≤ u)

include hgap hs in
theorem ds_island_near_trans {x y z : Lattice d}
    (hx : x ∈ L) (hz : z ∈ L) (hxy : dsL1 x y ≤ a) (hyz : dsL1 y z ≤ a) :
    dsL1 x z ≤ a := by
  rcases hgap x hx z hz with h | h
  · exact h
  · have hb := ds_l1_triangle x y z
    omega

include hgap hs in
theorem ds_island_center_eq {x y : Lattice d} (hx : x ∈ L) (hy : y ∈ L) (hn : dsL1 x y ≤ a) :
    dsIsland L a b x = dsIsland L a b y := by
  have hnear (w : Lattice d) (hu : w ∈ L) :
      dsL1 x w ≤ a ↔ dsL1 y w ≤ a := by
    constructor
    · intro h
      exact ds_island_near_trans L a u hgap hs hy hu ((ds_l1_comm y x).trans_le hn) h
    · intro h
      exact ds_island_near_trans L a u hgap hs hx hu hn h
  have he : L ∩ dsBall a x = L ∩ dsBall a y := by
    ext z
    constructor <;> rintro ⟨hz,hd⟩
    · exact ⟨hz,(hnear z hz).mp hd⟩
    · exact ⟨hz,(hnear z hz).mpr hd⟩
  unfold dsIsland
  rw [he]

def DSIslandIndex := {P : Set (Lattice d) // ∃ x ∈ L, P = dsIsland L a b x}

theorem ds_islands_cover :
    dsCloud L b = ⋃ P : DSIslandIndex L a b, P.val := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    have hx' : x ∈ L ∩ dsBall a x := ⟨hx,by simp [dsBall,ds_l1_self]⟩
    exact mem_iUnion.mpr ⟨⟨dsIsland L a b x,x,hx,rfl⟩,mem_iUnion₂.mpr ⟨x,hx',hxy⟩⟩
  · intro hy
    obtain ⟨⟨P,x,hx,rfl⟩,hy⟩ := mem_iUnion.mp hy
    obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨z,hz.1,hzy⟩

include hgap hs in
theorem ds_island_diameter (P : DSIslandIndex L a b) {x y : Lattice d}
    (hx : x ∈ P.val) (hy : y ∈ P.val) : dsL1 x y ≤ a+2*b := by
  obtain ⟨P,z,hz,rfl⟩ := P
  obtain ⟨v,hv,hvx⟩ := mem_iUnion₂.mp hx
  obtain ⟨w,hw,hwy⟩ := mem_iUnion₂.mp hy
  have hb := ds_island_near_trans L a u hgap hs hv.1 hw.1
    ((ds_l1_comm v z).trans_le hv.2) hw.2
  have h1 := ds_l1_triangle x v y
  have h2 := ds_l1_triangle v w y
  rw [ds_l1_comm x v] at h1
  change dsL1 v x ≤ b at hvx
  change dsL1 w y ≤ b at hwy
  omega

include hgap hs in
theorem ds_islands_separation (P Q : DSIslandIndex L a b) (hne : P ≠ Q)
    {x y : Lattice d} (hx : x ∈ P.val) (hy : y ∈ Q.val) :
    u < dsL1 x y + 2*b := by
  obtain ⟨P,z,hz,rfl⟩ := P
  obtain ⟨Q,z',hz',rfl⟩ := Q
  obtain ⟨v,hv,hvx⟩ := mem_iUnion₂.mp hx
  obtain ⟨w,hw,hwy⟩ := mem_iUnion₂.mp hy
  have hsep : u < dsL1 v w := by
    rcases hgap v hv.1 w hw.1 with h | h
    · apply False.elim
      apply hne
      apply Subtype.ext
      exact (ds_island_center_eq L a u b hgap hs hz hv.1 hv.2).trans
        ((ds_island_center_eq L a u b hgap hs hv.1 hw.1 h).trans
          (ds_island_center_eq L a u b hgap hs hz' hw.1 hw.2).symm)
    · exact h
  have h1 := ds_l1_triangle v x w
  have h2 := ds_l1_triangle x y w
  rw [ds_l1_comm y w] at h2
  change dsL1 v x ≤ b at hvx
  change dsL1 w y ≤ b at hwy
  omega

include hgap hs in
theorem dsPathIn_cloud_merge (e : Lattice d → Lattice d → Prop)
    (t M : ℕ) (O : Set (Lattice d))
    (hsym : Symmetric e) (hedge : ∀ x y, e x y → dsL1 x y ≤ t)
    (hold : ∀ x y, DSPathIn e O x y → dsL1 x y ≤ M)
    (hspace : M + 2*t + 2*b ≤ u)
    {x y : Lattice d} (h : DSPathIn e (O ∪ dsCloud L b) x y) :
    dsL1 x y ≤ a + 2*b + 2*(M+t) := by
  rw [ds_islands_cover L a b] at h
  refine dsPathIn_merged_diameter e t (a+2*b) M O (fun P : DSIslandIndex L a b => P.val)
    hsym hedge hold (fun P _ _ hx hy => ds_island_diameter L a u b hgap hs P hx hy) ?_ h
  intro P Q hne x hx y hy
  have hsep := ds_islands_separation L a u b hgap hs P Q hne hx hy
  omega

#print axioms dsPathIn_cloud_merge
end SIR
