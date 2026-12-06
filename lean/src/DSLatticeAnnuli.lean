import DSResidualRate
import LSSFiniteNoiseInduction

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

def dsL1 {d : ℕ} (x y : Lattice d) : ℕ :=
  ∑ j : Fin d, (x j - y j).natAbs

theorem ds_l1_self {d : ℕ} (x : Lattice d) : dsL1 x x = 0 := by simp [dsL1]

theorem ds_l1_comm {d : ℕ} (x y : Lattice d) : dsL1 x y = dsL1 y x := by
  unfold dsL1
  congr 1
  funext j
  rw [← Int.natAbs_neg (x j-y j),neg_sub]

theorem ds_l1_triangle {d : ℕ} (x y z : Lattice d) : dsL1 x z ≤ dsL1 x y + dsL1 y z := by
  rw [dsL1,dsL1,dsL1,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show x j - z j = (x j - y j) + (y j - z j) by ring]
  exact Int.natAbs_add_le _ _

def dsLatticeBox {d : ℕ} (r : ℕ) (x : Lattice d) : Finset (Lattice d) :=
  lssBox r x

theorem ds_l1_mem_box {d : ℕ} (r : ℕ) (x y : Lattice d) (h : dsL1 x y ≤ r) :
    y ∈ dsLatticeBox r x := by
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Finset.mem_Icc.mpr
  have hcoord : (x j-y j).natAbs ≤ r :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h
  have hh : ((x j-y j).natAbs : ℤ) ≤ (r : ℤ) := by exact_mod_cast hcoord
  omega

def dsRadiusBudget (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dsRadiusBudget u n + u n

def dsLatticeAnnuli {d : ℕ} (u : ℕ → ℕ) : ℕ → Lattice d → Finset (Lattice d) :=
  fun n x => (dsLatticeBox (u n) x).filter
    (fun y => 2*dsRadiusBudget u n < dsL1 x y ∧ dsL1 x y ≤ u n)

theorem ds_latticeAnnuli_mem {d : ℕ} (u : ℕ → ℕ) (n : ℕ) (x y : Lattice d) :
    y ∈ dsLatticeAnnuli u n x ↔ 2*dsRadiusBudget u n < dsL1 x y ∧ dsL1 x y ≤ u n := by
  rw [dsLatticeAnnuli,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨ds_l1_mem_box _ _ _ h.2,h⟩⟩

theorem ds_latticeSupport_radius {d : ℕ} (u : ℕ → ℕ) (n : ℕ) (x y : Lattice d)
    (hy : y ∈ dsSupport (dsLatticeAnnuli u) n x) : dsL1 x y ≤ dsRadiusBudget u n := by
  induction n generalizing x with
  | zero =>
    have hxy : y = x := by simpa [dsSupport] using hy
    subst y
    simp [ds_l1_self,dsRadiusBudget]
  | succ n ih =>
    simp only [dsSupport,Finset.mem_union,Finset.mem_biUnion] at hy
    rcases hy with hy | ⟨z,hz,hy⟩
    · exact (ih x hy).trans (Nat.le_add_right _ _)
    · have hzx := (ds_latticeAnnuli_mem u n x z).mp hz
      exact (ds_l1_triangle x z y).trans (by
        rw [dsRadiusBudget]
        have hc := ih z hy
        omega)

theorem ds_latticeSupport_disjoint {d : ℕ} (u : ℕ → ℕ) (n : ℕ) (x y : Lattice d)
    (hy : y ∈ dsLatticeAnnuli u n x) :
    Disjoint (dsSupport (dsLatticeAnnuli u) n x) (dsSupport (dsLatticeAnnuli u) n y) := by
  apply Finset.disjoint_left.mpr
  intro z hxz hyz
  have hx := ds_latticeSupport_radius u n x z hxz
  have hz := ds_latticeSupport_radius u n y z hyz
  have hh := ds_l1_triangle x z y
  rw [ds_l1_comm z y] at hh
  have hxy := ((ds_latticeAnnuli_mem u n x y).mp hy).1
  omega

#print axioms ds_latticeSupport_disjoint
end SIR
