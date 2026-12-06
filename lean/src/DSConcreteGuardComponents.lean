import DSGuardComponentLocalization

noncomputable section
open Classical Set
namespace SIR

theorem ds_concrete_guard_components {d : ℕ} (hd : 2 ≤ d) (Q : ℕ)
    (hQ : 128*(d+1)^2 ≤ Q) (g : ℕ → ℕ)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n) (s : SeedField d) (k : ℕ)
    (hgk : 64*(d+1)*g k ≤ dsQuadraticScales Q k) :
    let u := dsQuadraticScales Q
    let L := dsLayer (dsLatticeAnnuli u) (seedSet s) k
    let A := 2*dsRadiusBudget u k
    let M := 2*(d*dsPreviousScale Q k)
    let R := A+g k+M+d
    ∀ (i j : dsClusterCells L A) {x y : Lattice d},
      x ∈ dsBoxRegion (dsClusterCenter i) R →
      y ∈ dsBoxRegion (dsClusterCenter j) R →
      DSPathIn DSStarAdjacent (dsMetricPrefix Q g s (k+1)) x y → i = j := by
  let u := dsQuadraticScales Q
  let v := dsPreviousScale Q k
  let L := dsLayer (dsLatticeAnnuli u) (seedSet s) k
  let A := 2*dsRadiusBudget u k
  let M := 2*(d*v)
  let R := A+g k+M+d
  let T := (d+1)^2
  have ht : d ≤ T := by dsimp [T]; nlinarith [sq_nonneg (d:ℤ)]
  have ht1 : 1 ≤ T := by dsimp [T]; exact one_le_pow₀ (by omega)
  have hQt : 128*T ≤ Q := hQ
  have h24 : 24 ≤ Q := by omega
  have hQd : 8*d ≤ Q := by omega
  have hV : 128*T*v ≤ u k :=
    (Nat.mul_le_mul_right v hQt).trans (ds_quadscales_ratio Q (by omega) k)
  have hU : 128*T ≤ u k := hQt.trans (ds_quadscales_base_le Q (by omega) k)
  have hA : A ≤ 4*v := by
    have hh := ds_quadscales_budget Q (by omega) k
    dsimp [A,u,v]
    omega
  have hR : R ≤ (2*d+5)*(v+1)+g k := by
    have hv : A+M ≤ (2*d+4)*v := by
      dsimp [M]
      rw [show (2*d+4)*v = 2*(d*v)+4*v by ring]
      omega
    dsimp [R]
    have hRv : (2*d+4)*v ≤ (2*d+5)*v := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ]
    omega
  have hM : M+2*d ≤ 2*(d+1)*(v+1) := by
    dsimp [M]
    calc
      _ = (2*d)*(v+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hCoeff : 2*(d+1)+2*d*(2*d+5) ≤ 16*T := by
    dsimp [T]
    nlinarith [sq_nonneg (d:ℤ)]
  have hbudget : M+2*d+2*(d*R) ≤ 16*T*(v+1)+2*d*g k := by
    calc
      _ ≤ 2*(d+1)*(v+1) + 2*d*((2*d+5)*(v+1)+g k) := by
        apply Nat.add_le_add hM
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*d) hR
      _ = (2*(d+1)+2*d*(2*d+5))*(v+1) + 2*d*g k := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hCoeff) _
  have hsize : M+2*d+2*(d*R) ≤ u k := by
    apply hbudget.trans
    have h1 : 8*(16*T*v) ≤ u k := by simpa [Nat.mul_assoc,← Nat.mul_assoc 8] using hV
    have h2 : 8*(16*T) ≤ u k := by simpa [← Nat.mul_assoc] using hU
    have hg' : 32*(2*d*g k) ≤ u k := by
      have he : 32*(2*d*g k) = 64*d*g k := by ring
      rw [he]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ d))).trans hgk
    rw [Nat.mul_succ]
    omega
  have hApart : M+2*d+2*(A+g k) ≤ u k := by
    have h1 : A+g k ≤ R := by dsimp [R]; omega
    have h2 : R ≤ d*R := by
      simpa using Nat.mul_le_mul_right R (show 1 ≤ d by omega)
    omega
  have hold (x y) (p : DSPathIn DSStarAdjacent (dsMetricPrefix Q g s k) x y) :
      dsL1 x y ≤ M := ds_concrete_filled_star_diameter hd Q h24 hQd g hg8 (seedSet s) k p
  have hCover := ds_annular_new_fill_containers hd Q h24 g s k M hold hApart
  dsimp only
  intro i j x y hx hy hp
  exact ds_guard_component_cannot_switch _ _ dsClusterCenter R M (u k) hCover hold
    (ds_annular_center_geometry Q h24 s k).1 hsize hx hy hp

#print axioms ds_concrete_guard_components
end SIR
