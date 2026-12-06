import DSSuccessorLeafSplit

noncomputable section
open Classical Set
namespace SIR

theorem ds_fill_ball {d : ℕ} (hd : 1 ≤ d) (a : Lattice d) (r : ℕ) :
    dsFill (dsBall r a) = dsBall r a := by
  refine Subset.antisymm ?_ (fun _ h => Or.inl h)
  intro x hx
  by_contra hn
  let i : Fin d := ⟨0,by omega⟩
  let s : ℤ := if a i ≤ x i then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split <;> simp
  apply ds_ray_not_filled x i s hs ?_ hx
  intro n hmem
  have hi : (a i - x i).natAbs ≤ (a i - (x i+s*n)).natAbs := by
    dsimp [s]
    split <;> rename_i he <;> simp only [one_mul,neg_mul,neg_add_rev] <;> omega
  have hh : dsL1 a x ≤ dsL1 a (Function.update x i (x i+s*n)) := by
    apply Finset.sum_le_sum
    intro j _
    change (a j - x j).natAbs ≤ (a j-(Function.update x i (x i+s*n)) j).natAbs
    by_cases hj : j = i
    · subst j
      simpa using hi
    · simp [Function.update_of_ne hj]
  exact hn (hh.trans hmem)

theorem ds_interval_l1_le {d : ℕ} {a x y : Lattice d} (hy : y ∈ dsCoordinateInterval a x) :
    dsL1 a y ≤ dsL1 a x := by
  apply Finset.sum_le_sum
  intro i _
  have h := hy i
  change (a i-y i).natAbs ≤ (a i-x i).natAbs
  omega

theorem ds_ball_connected_from_center {d : ℕ} (a : Lattice d) (r : ℕ)
    {x : Lattice d} (hx : x ∈ dsBall r a) : ExternalConnectedIn (dsBall r a) a x := by
  have hwalk (x y : Lattice d) (n : ℕ) (p : DSRedWalk (dsBall r a) x n y) :
      ExternalConnectedIn (dsBall r a) x y := by
    induction p with
    | refl hx => exact .refl x hx
    | step _ he hx ih => exact .step ih he hx
  exact hwalk _ _ _ (ds_redWalk_mono (fun _ hz => (ds_interval_l1_le hz).trans hx)
    (ds_rectangular_walk a x))

theorem ds_ball_connect {d : ℕ} (a : Lattice d) (r : ℕ) {x y : Lattice d}
    (hx : x ∈ dsBall r a) (hy : y ∈ dsBall r a) : ExternalConnectedIn (dsBall r a) x y :=
  ds_conn_trans (ds_conn_reverse (ds_ball_connected_from_center a r hx))
    (ds_ball_connected_from_center a r hy)

theorem ds_ball_sep_of_center_sep {d : ℕ} {a b x y : Lattice d} {r Q : ℕ}
    (hQ : 2*r+d ≤ Q) (hab : Q < dsL1 a b)
    (hx : x ∈ dsBall r a) (hy : y ∈ dsBall r b) :
    ¬ DSStarAdjacent x y := by
  intro he
  have h1 := ds_l1_triangle a x b
  have h2 := ds_l1_triangle x y b
  have h3 := ds_star_l1 he
  rw [ds_l1_comm y b] at h2
  change dsL1 a x ≤ r at hx
  change dsL1 b y ≤ r at hy
  omega

theorem ds_cloud_star_component {d : ℕ} {S : Set (Lattice d)} {r Q : ℕ}
    (hQ : 2*r+d ≤ Q) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b)
    {x a : Lattice d} (ha : a ∈ S) (hx : x ∈ dsBall r a) :
    dsStarComp (dsCloud S r) x = dsBall r a := by
  have hSub : dsBall r a ⊆ dsCloud S r := fun y hy => mem_iUnion₂.mpr ⟨a,ha,hy⟩
  refine Subset.antisymm ?_ ?_
  · intro y hy
    change DSPathIn DSStarAdjacent (dsCloud S r) x y at hy
    induction hy with
    | refl _ => exact hx
    | @step v w p he hz ih =>
      obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.mp hz
      by_cases hab : a = b
      · simpa [hab] using hzb
      · exact (ds_ball_sep_of_center_sep hQ (hsep a ha b hb hab) ih hzb he).elim
  · intro y hy
    have hp := ds_ball_connect a r hx hy
    induction hp with
    | refl h => exact DSPathIn.refl (hSub h)
    | @step v w p he hz ih =>
      have hv : v ∈ dsBall r a := by cases p <;> assumption
      exact DSPathIn.step (ih hv) (ds_nn_star he) (hSub hz)

theorem ds_fill_separated_cloud {d : ℕ} (hd : 2 ≤ d) {S : Set (Lattice d)} {r Q : ℕ}
    (hQ : 2*r+d ≤ Q) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b) :
    dsFill (dsCloud S r) = dsCloud S r := by
  refine Subset.antisymm ?_ (fun _ h => Or.inl h)
  intro y hy
  obtain ⟨x,hx,hxy⟩ := ds_fill_star_cover hd _ y hy
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
  rw [ds_cloud_star_component hQ hsep ha hxa,ds_fill_ball (by omega) a r] at hxy
  exact mem_iUnion₂.mpr ⟨a,ha,hxy⟩

theorem ds_layer_zero_sep {d : ℕ} (Q : ℕ) (s : SeedField d)
    {a b : Lattice d}
    (ha : a ∈ dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) 0)
    (hb : b ∈ dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) 0)
    (hab : a ≠ b) : Q < dsL1 a b := by
  rcases ds_layer_gap (dsQuadraticScales Q) (seedSet s) 0 ha hb with h | h
  · simp only [dsRadiusBudget,mul_zero,Nat.le_zero] at h
    apply False.elim
    apply hab
    funext i
    have hh := ds_l1_coordinate a b i
    omega
  · simpa [dsQuadraticScales] using h

theorem ds_metricPrefix_one_eq_cloud {d : ℕ} (Q : ℕ) (hd : 2 ≤ d)
    (r : ℕ → ℕ) (hQ : 2*r 0 + d ≤ Q) (s : SeedField d) :
    dsMetricPrefix Q r s 1 =
      dsCloud (dsLayer (dsLatticeAnnuli (dsQuadraticScales Q)) (seedSet s) 0) (r 0) := by
  unfold dsMetricPrefix
  rw [show (1:ℕ)=0+1 from rfl, ds_rawPrefix_succ, ds_rawPrefix_zero,empty_union]
  exact ds_fill_separated_cloud hd hQ (fun a ha b hb hne => ds_layer_zero_sep Q s ha hb hne)

#print axioms ds_fill_separated_cloud
#print axioms ds_metricPrefix_one_eq_cloud
end SIR
