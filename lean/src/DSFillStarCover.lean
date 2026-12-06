import DSFiniteHoleBoundary

noncomputable section
open Classical Set
namespace SIR

def dsStarComp {d : ℕ} (C : Set (Lattice d)) (a : Lattice d) : Set (Lattice d) :=
  {b | DSPathIn DSStarAdjacent C a b}

theorem ds_path_mono {d : ℕ} {e : Lattice d → Lattice d → Prop}
    {C D : Set (Lattice d)} (h : C ⊆ D) {a b : Lattice d} (p : DSPathIn e C a b) :
    DSPathIn e D a b := by
  induction p with
  | refl ha => exact .refl (h ha)
  | step _ he hb ih => exact .step ih he (h hb)

theorem ds_cube_finite {d : ℕ} (r : ℕ) : (dsCube (d:=d) r).Finite := by
  apply (dsLatticeBox (d:=d) r 0).finite_toSet.subset
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have h := hx i
  simpa using h

theorem ds_fill_star_cover {d : ℕ} (hd : 2 ≤ d) (C : Set (Lattice d))
    (x : Lattice d) (hx : x ∈ dsFill C) :
    ∃ a ∈ C, x ∈ dsFill (dsStarComp C a) := by
  by_cases hxC : x ∈ C
  · exact ⟨x,hxC,Or.inl (.refl hxC)⟩
  let H := {y | ExternalConnectedIn Cᶜ x y}
  have hf : H.Finite := hx.resolve_left hxC
  have hxH : x ∈ H := .refl x hxC
  have hH : ∀ y ∈ H, ExternalConnectedIn H x y := by
    intro y hy
    change ExternalConnectedIn Cᶜ x y at hy
    induction hy with
    | refl hx => exact .refl x (.refl x hx)
    | step h he hy ih => exact .step ih he (ExternalConnectedIn.step h he hy)
  obtain ⟨U,hdisj,hB,hstar,_,r,hr⟩ := ds_finiteHole_star_boundary hd hf hxH hH
  have hxU : x ∈ Uᶜ := fun h => disjoint_left.mp hdisj h hxH
  have hU : ∃ y, y ∈ U := by
    let i : Fin d := ⟨0,by omega⟩
    let y : Lattice d := fun _ => (r:ℤ)+1
    refine ⟨y,hr ?_⟩
    intro hc
    have h := (hc i).2
    change (r:ℤ)+1 ≤ r at h
    omega
  have hBU : dsExposedBoundary U ⊆ C := hB.trans (ds_connected_component_boundary C x)
  obtain ⟨y,hy⟩ := hU
  have hyNot : ¬ ExternalConnectedIn Uᶜ x y := by
    intro hh
    have hy' : y ∈ Uᶜ := by cases hh <;> assumption
    exact hy' hy
  obtain ⟨z,a,hz,he,_,ha⟩ :=
    ds_conn_first_exit hxU (ds_connected_lattice hd x y) hyNot
  have hzU : z ∈ Uᶜ := by cases hz <;> assumption
  have haB : a ∈ dsExposedBoundary U :=
    ⟨Classical.not_not.mp ha,z,hzU,ds_adjacent_symm he⟩
  let K := dsStarComp C a
  have hBK : dsExposedBoundary U ⊆ K :=
    fun z hz => ds_path_mono hBU (hstar a haB z hz)
  have hborder : dsOuterBoundary Uᶜ ⊆ K := by
    rintro z ⟨hz,v,hv,hev⟩
    exact hBK ⟨Classical.not_not.mp hz,v,hv,ds_adjacent_symm hev⟩
  refine ⟨a,hBU haB,Or.inr ((ds_cube_finite r).subset ?_)⟩
  intro z hz
  by_contra hn
  have hh := ds_conn_stays_inside hxU hborder hz
  exact hh (hr hn)

#print axioms ds_fill_star_cover
end SIR
