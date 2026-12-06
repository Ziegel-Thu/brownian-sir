import DSStarHullAbsorption

noncomputable section
open Classical Set
namespace SIR

theorem ds_ray_not_filled {d : ℕ} {C : Set (Lattice d)} (x : Lattice d)
    (i : Fin d) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : ∀ n : ℕ, Function.update x i (x i + s * n) ∉ C) : x ∉ dsFill C := by
  let f (n : ℕ) := Function.update x i (x i + s * n)
  have h0 : f 0 = x := by simp [f]
  have hpath (n) : ExternalConnectedIn Cᶜ x (f n) := by
    induction n with
    | zero =>
      rw [h0]
      exact .refl x (h0 ▸ h 0)
    | succ n ih =>
      refine .step ih ⟨i,?_,?_⟩ (h _)
      · simp only [f, Function.update_self, Nat.cast_succ, mul_add, mul_one]
        rcases hs with hs | hs <;> rw [hs] <;> omega
      · intro j hj
        simp [f, Function.update_of_ne hj]
  rintro (hx | hx)
  · have hmem : f 0 ∈ C := by rwa [h0]
    exact h 0 hmem
  · let D := {y | ExternalConnectedIn Cᶜ x y}
    have hfin : D.Finite := hx
    letI : Finite D := hfin.to_subtype
    let g (n : ℕ) : D := ⟨f n,hpath n⟩
    have hg : Function.Injective g := by
      intro n m hnm
      have hh := congrFun (congrArg Subtype.val hnm) i
      change f n i = f m i at hh
      simp only [f,Function.update_self] at hh
      rcases hs with hs | hs <;> rw [hs] at hh <;> simp at hh <;> omega
    letI := Finite.of_injective g hg
    exact not_finite ℕ

theorem ds_fill_preserves_box {d : ℕ} {C : Set (Lattice d)}
    (a : Lattice d) (R : ℕ) (h : C ⊆ ↑(dsLatticeBox R a)) :
    dsFill C ⊆ ↑(dsLatticeBox R a) := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Icc.mpr
  have hB (z : Lattice d) (hz : z ∈ C) :
      a i - (R : ℤ) ≤ z i ∧ z i ≤ a i + (R : ℤ) :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h hz) i)
  constructor
  · by_contra hn
    apply ds_ray_not_filled x i (-1) (Or.inr rfl) ?_ hx
    intro n hmem
    have hh := (hB _ hmem).1
    simp only [Function.update_self] at hh
    omega
  · by_contra hn
    apply ds_ray_not_filled x i 1 (Or.inl rfl) ?_ hx
    intro n hmem
    have hh := (hB _ hmem).2
    simp only [Function.update_self] at hh
    omega

theorem ds_l1_le_of_in_box {d : ℕ} {R : ℕ} {a x : Lattice d}
    (hx : x ∈ dsLatticeBox R a) : dsL1 a x ≤ d * R := by
  have h (i : Fin d) : (a i - x i).natAbs ≤ R := by
    have hh : a i - (R : ℤ) ≤ x i ∧ x i ≤ a i + (R : ℤ) :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    omega
  calc
    dsL1 a x ≤ ∑ _i : Fin d, R := Finset.sum_le_sum fun i _ => h i
    _ = d * R := by simp

#print axioms ds_ray_not_filled
#print axioms ds_fill_preserves_box
#print axioms ds_l1_le_of_in_box
end SIR
