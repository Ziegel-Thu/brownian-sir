import DSCubeShellWalk
import DSFillBoxBound

noncomputable section
open Classical Set
namespace SIR

theorem ds_boxRegion_eq {d : ℕ} (a : Lattice d) (r : ℕ) :
    dsBoxRegion a r = ↑(dsLatticeBox r a) := by
  ext y
  exact ⟨fun h => Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (h i)),
    fun h i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)⟩

theorem ds_boxRegion_mono {d : ℕ} (a : Lattice d) :
    Monotone (dsBoxRegion a) := by
  intro r R h x hx i
  have hxi := hx i
  omega

theorem ds_box_exit {d : ℕ} (a : Lattice d) (r : ℕ) {x y : Lattice d}
    (hx : x ∈ dsBoxRegion a r) (he : ExternalAdjacent x y) :
    y ∈ dsBoxRegion a (r+1) := by
  obtain ⟨i,hi,ho⟩ := he
  intro j
  have hh := hx j
  by_cases hj : j = i
  · subst j
    rcases hi with hi | hi <;> omega
  · rw [ho j hj]
    omega

theorem ds_box_exit_shell {d : ℕ} (a : Lattice d) (r : ℕ) {x y : Lattice d}
    (hx : x ∈ dsBoxRegion a r) (hy : y ∉ dsBoxRegion a r) (he : ExternalAdjacent x y) :
    y ∈ dsBoxShell a (r+1) := by
  have hy' := ds_box_exit a r hx he
  refine ⟨hy',?_⟩
  change ¬ ∀ i, _ at hy
  push_neg at hy
  obtain ⟨i,hi⟩ := hy
  have hh := hy' i
  exact ⟨i,by omega⟩

theorem ds_cube_center_capture {d : ℕ} (hd : 2 ≤ d) {κ : ℝ}
    (hκ : (4:ℝ)*(d+1) < κ) {S : Set (Lattice d)}
    (a : Lattice d) (r : ℕ) (R : ℕ := r+1)
    (hR : R = r+1) (hseed : S ∩ dsBoxRegion a (R+1) ⊆ {a})
    {h : ExternalSSPInput d} {T : ℝ} (ha : DSRestrictedSSP κ S (dsBoxRegion a (R+1)) h T) :
    dsBlueAt h T ∩ dsBoxRegion a (R+1) ⊆ dsBoxRegion a r := by
  subst R
  let M := dsBoxRegion a (r+1+1)
  let C := dsBoxRegion a r
  let G := dsBoxShell a (r+1)
  have hWM : G ⊆ M := fun _ hy => ds_boxRegion_mono a (Nat.le_succ _) hy.1
  have hS : S ∩ M ⊆ C := by
    intro y hy
    have he : y = a := hseed hy
    subst y
    intro i
    omega
  have hIn : Disjoint (dsInnerBoundary M) C := by
    apply disjoint_left.mpr
    rintro y ⟨_,z,hzm,he⟩ hy
    exact hzm (ds_boxRegion_mono a (Nat.le_succ _) (ds_box_exit a r hy (ds_adjacent_symm he)))
  have hdist : ∀ x ∈ S ∩ M, ∀ y ∈ G, r+1 ≤ dsL1 x y := by
    intro x hx y hy
    have he : x = a := hseed hx
    subst x
    obtain ⟨_,i,hi⟩ := hy
    have hx : (a i-y i).natAbs ≤ dsL1 a y :=
      Finset.single_le_sum (f := fun j => (a j - y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases hi with hi | hi <;> omega
  have hr := ha.red_clock_pos
  have hh : κ * h.r = h.ξ := by rw [ha.ratio,div_mul_cancel₀ _ hr.ne']
  have ht : ((4:ℝ)*(d+1))*h.r < h.ξ := hh ▸ mul_lt_mul_of_pos_right hκ hr
  have hf : ((4*(r+1)*(d+1):ℕ):ℝ)*h.r < ((r+1:ℕ):ℝ)*h.ξ := by
    push_cast
    calc
      _ = ((r:ℝ)+1) * (((4:ℝ)*(d+1))*h.r) := by ring
      _ < _ := mul_lt_mul_of_pos_left ht (by positivity)
  exact ds_oneScale_local_capture ha hS hWM Subset.rfl hIn
    (fun _ hx _ _ he hy => ds_box_exit_shell a r hx hy he)
    (4*(r+1)*(d+1)) (r+1) (fun _ hx _ hy => ds_shell_walk hd a (r+1) hx hy) hdist hf

#print axioms ds_cube_center_capture
end SIR
