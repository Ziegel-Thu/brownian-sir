import DSBoundaryConnected
import DSFillNewWitness

noncomputable section
open Classical Set
namespace SIR

theorem ds_finite_contained_cube {d : ℕ} {H : Set (Lattice d)} (hf : H.Finite) :
    ∃ r, H ⊆ dsCube r := by
  let r := hf.toFinset.sup (fun y => dsL1 0 y)
  refine ⟨r, ?_⟩
  intro y hy i
  have h1 : dsL1 0 y ≤ r := Finset.le_sup (hf.mem_toFinset.mpr hy)
  have h2 : ((0 : Lattice d) i - y i).natAbs ≤ dsL1 0 y :=
    Finset.single_le_sum (f := fun j => ((0 : Lattice d) j - y j).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hh := h2.trans h1
  change ((0 : ℤ) - y i).natAbs ≤ r at hh
  change -(r : ℤ) ≤ y i ∧ y i ≤ r
  omega

theorem ds_finiteHole_star_boundary {d : ℕ} (hd : 2 ≤ d) {H : Set (Lattice d)}
    (hf : H.Finite) {x : Lattice d} (hx : x ∈ H)
    (hc : ∀ y ∈ H, ExternalConnectedIn H x y) :
    ∃ U : Set (Lattice d), Disjoint U H ∧
      dsExposedBoundary U ⊆ dsOuterBoundary H ∧
      (∀ y ∈ dsExposedBoundary U, ∀ z ∈ dsExposedBoundary U,
        DSPathIn DSStarAdjacent (dsExposedBoundary U) y z) ∧
      (∀ y ∈ Uᶜ, ∀ z ∈ Uᶜ, ExternalConnectedIn Uᶜ y z) ∧
      ∃ r, (dsCube r)ᶜ ⊆ U := by
  obtain ⟨r,hr⟩ := ds_finite_contained_cube hf
  let i : Fin d := ⟨0,by omega⟩
  let u : Lattice d := fun _ => (r : ℤ) + 1
  have hu : u ∉ dsCube r := by
    intro hu
    have hi := (hu i).2
    change (r : ℤ) + 1 ≤ r at hi
    omega
  let U := {z | ExternalConnectedIn Hᶜ u z}
  have hUout : ∀ z ∈ U, z ∉ H := by
    intro z hz
    change ExternalConnectedIn Hᶜ u z at hz
    cases hz <;> assumption
  have hUconn : ∀ y ∈ U, ∀ z ∈ U, ExternalConnectedIn U y z := by
    have h (y) (hy : ExternalConnectedIn Hᶜ u y) : ExternalConnectedIn U u y := by
      induction hy with
      | refl hu => exact .refl u (.refl u hu)
      | step h he hw ih => exact .step ih he (ExternalConnectedIn.step h he hw)
    exact fun y hy z hz => ds_conn_trans (ds_conn_reverse (h y hy)) (h z hz)
  have hdisj : Disjoint U H := disjoint_left.mpr hUout
  have hstep (z) (hz : z ∉ U) (w) (hw : w ∈ U) (he : ExternalAdjacent z w) : z ∈ H := by
    by_contra hn
    exact hz (ExternalConnectedIn.step hw (ds_adjacent_symm he) hn)
  have hCconn1 (y) (hy : y ∉ U) : ExternalConnectedIn Uᶜ y x := by
    by_cases hh : ExternalConnectedIn Uᶜ y x
    · exact hh
    obtain ⟨v,w,hv,hadj,_,hwU⟩ :=
      ds_conn_first_exit hy (ds_connected_lattice hd y x) hh
    have hwU' : w ∈ U := Classical.not_not.mp hwU
    have hvU : v ∉ U := by
      change ExternalConnectedIn Uᶜ y v at hv
      cases hv <;> assumption
    have hvH := hstep v hvU w hwU' hadj
    have hsub : H ⊆ Uᶜ := fun z hz hu => hUout z hu hz
    exact ds_conn_trans hv (ds_conn_mono hsub (ds_conn_reverse (hc v hvH)))
  have hCconn : ∀ y ∈ Uᶜ, ∀ z ∈ Uᶜ, ExternalConnectedIn Uᶜ y z :=
    fun y hy z hz => ds_conn_trans (hCconn1 y hy) (ds_conn_reverse (hCconn1 z hz))
  refine ⟨U,hdisj,?_,?_,hCconn,r,?_⟩
  · rintro y ⟨hy,z,hz,he⟩
    exact ⟨hUout y hy,z,hstep z hz y hy (ds_adjacent_symm he),ds_adjacent_symm he⟩
  · exact fun y hy z hz => ds_exposedBoundary_starConnected U hUconn hCconn hy hz
  · intro z hz
    have hsub : (dsCube r)ᶜ ⊆ Hᶜ := fun w hw h => hw (hr h)
    exact ds_conn_mono hsub (ds_cube_compl_connected hd r hu hz)

#print axioms ds_finite_contained_cube
#print axioms ds_finiteHole_star_boundary
end SIR
