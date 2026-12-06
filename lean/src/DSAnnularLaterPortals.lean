import DSClusterSuccessorPortals

noncomputable section
open Classical Set
namespace SIR

def dsPrevGuardSize (d Q k : ℕ) : ℕ := 2*(d*dsPreviousScale Q k)
def dsAnnularChangedRadius (d Q k r : ℕ) : ℕ :=
  2*dsRadiusBudget (dsQuadraticScales Q) k+r+dsPrevGuardSize d Q k+d

theorem ds_annular_portals_at_scale {d : ℕ} (hd : 2 ≤ d) (Q : ℕ)
    (hQ : 128*(d+1)^2 ≤ Q) (c g : ℕ → ℕ) (hcg : ∀ n, c n ≤ g n)
    (hg8 : ∀ n, 8*g n ≤ dsQuadraticScales Q n)
    (s : SeedField d) (k delta : ℕ)
    (hgk : 64*(d+1)*g k ≤ dsQuadraticScales Q k)
    (hOld : DSStageMetric (dsMetricPrefix Q c s k) (dsMetricPrefix Q g s k) 2)
    (hIso : d*(dsAnnularChangedRadius d Q k (c k)+14*(dsPrevGuardSize d Q k+1)+dsPrevGuardSize d Q k+2)
        +d*dsAnnularChangedRadius d Q k (c k) ≤ dsQuadraticScales Q k)
    (hBuf : 2*delta+d*(dsAnnularChangedRadius d Q k (c k)+7*(dsPrevGuardSize d Q k+1)
        +dsPrevGuardSize d Q k+2) ≤ g k) :
    DSPortalPair (dsMetricPrefix Q c s k) (dsMetricPrefix Q c s (k+1)) (dsMetricPrefix Q g s (k+1))
      (delta+dsMacroRepairBudget d (dsAnnularChangedRadius d Q k (c k)) (dsPrevGuardSize d Q k)) delta := by
  let u := dsQuadraticScales Q
  let L := dsLayer (dsLatticeAnnuli u) (seedSet s) k
  let A := 2*dsRadiusBudget u k
  let M := dsPrevGuardSize d Q k
  let P := dsAnnularChangedRadius d Q k (c k)
  let R := dsAnnularChangedRadius d Q k (g k)
  have hD : d ≤ (d+1)^2 := by nlinarith [sq_nonneg (d:ℤ)]
  have hb : 1 ≤ (d+1)^2 := one_le_pow₀ (by omega)
  have h24 : 24 ≤ Q := by omega
  have hQd : 8*d ≤ Q := by omega
  have hc8 (k) : 8*c k ≤ u k := (Nat.mul_le_mul_left _ (hcg k)).trans (hg8 k)
  have hM (b : ℕ → ℕ) (hf : ∀ n, 8*b n ≤ u n) (x y) :
      DSPathIn DSStarAdjacent (dsMetricPrefix Q b s k) x y → dsL1 x y ≤ M :=
    ds_concrete_filled_star_diameter hd Q h24 hQd b hf (seedSet s) k
  have hsep : M+2*d+2*(A+c k) ≤ u k := by
    have hp : c k ≤ A+c k := by omega
    have h1 : M+2*d+2*(A+c k) ≤ 2*P := by
      change M+2*d+2*(A+c k) ≤ 2*(A+c k+M+d)
      omega
    have h2 : 2*P ≤ d*P := Nat.mul_le_mul_right _ hd
    have h3 : d*(P+14*(M+1)+M+2)+d*P ≤ u k := hIso
    exact h1.trans (h2.trans (by omega))
  have hGuard (i : dsClusterCells L A) : dsBall (g k) (dsClusterCenter i) ⊆
      dsMetricPrefix Q g s (k+1) := by
    intro x hx
    rw [ds_metricPrefix_succ_raw_cloud]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨dsClusterCenter i,ds_cluster_center_mem i,hx⟩))
  apply ds_cluster_successor_portals hd _ _ _ _ (fun i : dsClusterCells L A => dsClusterCenter i)
    P R M delta (u k) (g k)
  · exact ds_metricPrefix_mono_time _ _ _ (Nat.le_succ _)
  · exact ds_metricPrefix_mono_radius _ hcg _ _
  · exact ds_metricPrefix_mono_time _ _ _ (Nat.le_succ _)
  · exact fun x y h => hM g hg8 x y (ds_conn_to_star_path h)
  · exact hOld
  · exact ds_annular_new_fill_containers hd Q h24 c s k M (hM c hc8) hsep
  · have hh := hcg k
    dsimp [P,R,dsAnnularChangedRadius]
    omega
  · exact fun i j _ _ hx hy hp => ds_concrete_guard_components hd Q hQ g hg8 s k hgk i j hx hy
      (ds_conn_to_star_path hp)
  · exact (ds_annular_center_geometry Q h24 s k).1
  · exact hIso
  · exact hGuard
  · exact hBuf

#print axioms ds_annular_portals_at_scale
end SIR
