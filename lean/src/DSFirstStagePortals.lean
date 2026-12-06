import DSBallPairRepair

noncomputable section
open Classical Set
namespace SIR

theorem ds_cloud_subset_radius {d : ℕ} (S : Set (Lattice d)) {r g : ℕ} (hrg : r ≤ g) :
    dsCloud S r ⊆ dsCloud S g := by
  intro x hx
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨a,ha,hxa.trans hrg⟩

theorem ds_cloud_excursion_restricted {d : ℕ} {S V : Set (Lattice d)} {g Q : ℕ}
    (hQ : 2*g+d ≤ Q) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b)
    {w : Lattice d → Lattice d → ℕ} {x z : Lattice d} {k : ℕ}
    (hp : DSOpenExcursion ExternalAdjacent V (dsCloud S g)ᶜ w x k z) :
    (x = z ∧ k = 0) ∨
      ∃ a ∈ S, z ∈ dsBall g a ∧
        DSGraphRoute ExternalAdjacent (insert x (dsBall g a)) w x k z := by
  induction hp with
  | refl _ _ => exact Or.inl ⟨rfl,rfl⟩
  | @step k y z p he hz hzc ih =>
    have hzC : z ∈ dsCloud S g := Classical.not_not.mp hzc
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.mp hzC
    rcases ih with ⟨rfl,rfl⟩ | ⟨a,ha,hya,hw⟩
    · exact Or.inr ⟨b,hb,hzb,.step (.refl (mem_insert _ _)) he (mem_insert_of_mem _ hzb)⟩
    · have hab : a = b := by
        by_contra hn
        exact ds_ball_sep_of_center_sep hQ (hsep a ha b hb hn) hya hzb (ds_nn_star he)
      subst b
      exact Or.inr ⟨a,ha,hzb,.step hw he (mem_insert_of_mem _ hzb)⟩

theorem ds_cloud_ball_safe_around_center {d : ℕ} {S : Set (Lattice d)} {r Q : ℕ}
    (hQ : d*(r+1)+r ≤ Q) (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b)
    {a : Lattice d} (ha : a ∈ S) :
    (dsBall r a)ᶜ ∩ dsBoxRegion a (r+1) ⊆ (dsCloud S r)ᶜ := by
  rintro x ⟨hx,hbox⟩ hO
  obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp hO
  by_cases hab : a = b
  · subst b
    exact hx hxb
  · rw [ds_boxRegion_eq] at hbox
    have h1 := ds_l1_le_of_in_box hbox
    have h2 := ds_l1_triangle a x b
    rw [ds_l1_comm x b] at h2
    have h3 := hsep a ha b hb hab
    change dsL1 b x ≤ r at hxb
    omega

theorem ds_cloud_guard_excursion_safe {d : ℕ} {S : Set (Lattice d)} {r g Q : ℕ}
    (hQ : 2*g+d ≤ Q) (hrg : r ≤ g)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b)
    {a x y : Lattice d} (ha : a ∈ S) (hx : x ∉ dsCloud S g) (hy : y ∉ dsCloud S g) :
    (insert y (insert x (dsBall g a))) \ dsBall r a ⊆ (dsCloud S r)ᶜ := by
  intro z ⟨hz,hzn⟩ hO
  rcases mem_insert_iff.mp hz with rfl | hz
  · exact hy (ds_cloud_subset_radius _ hrg hO)
  rcases mem_insert_iff.mp hz with rfl | hza
  · exact hx (ds_cloud_subset_radius _ hrg hO)
  obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.mp hO
  by_cases hab : a = b
  · subst b
    exact hzn hzb
  · have hstar : DSStarAdjacent z z := by intro i; simp
    exact ds_ball_sep_of_center_sep hQ (hsep a ha b hb hab) hza (hzb.trans hrg) hstar

theorem ds_first_cloud_portal_pair {d : ℕ} (hd : 2 ≤ d)
    (S : Set (Lattice d)) (r g Q : ℕ) (hrg : r ≤ g)
    (hQ : 2*g+d ≤ Q) (hQr : d*(r+1)+r ≤ Q)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q < dsL1 a b) :
    DSPortalPair (∅ : Set (Lattice d)) (dsCloud S r) (dsCloud S g)
      ((g-r)+4*(r+1)*(d+2)) (g-r) := by
  have transfer (v : Lattice d → Lattice d → ℕ) (V : Set (Lattice d))
      {x b y : Lattice d} {k : ℕ}
      (hp : DSOpenExcursion ExternalAdjacent V (dsCloud S g)ᶜ v x k b)
      (he : ExternalAdjacent b y) (hy : y ∉ dsCloud S g) :
      (x = b ∧ k = 0 ∧ x ∉ dsCloud S r) ∨
        ∃ a ∈ S, x ∉ dsBall g a ∧ y ∉ dsBall g a ∧
          (insert y (insert x (dsBall g a))) \ dsBall r a ⊆ (dsCloud S r)ᶜ ∧
          DSGraphRoute ExternalAdjacent (insert y (insert x (dsBall g a))) v x (k+v b y) y := by
    have hx : x ∉ dsCloud S g := (ds_open_excursion_start hp).2
    rcases ds_cloud_excursion_restricted hQ hsep hp with ⟨h1,h2⟩ | ⟨a,ha,_,hroute⟩
    · exact Or.inl ⟨h1,h2,fun h => hx (ds_cloud_subset_radius S hrg h)⟩
    · have hx' : x ∉ dsBall g a := fun h => hx (mem_iUnion₂.mpr ⟨a,ha,h⟩)
      have hy' : y ∉ dsBall g a := fun h => hy (mem_iUnion₂.mpr ⟨a,ha,h⟩)
      refine Or.inr ⟨a,ha,hx',hy',ds_cloud_guard_excursion_safe hQ hrg hsep ha hx hy,?_⟩
      have p (b k) (p : DSGraphRoute ExternalAdjacent (insert x (dsBall g a)) v x k b) :
          DSGraphRoute ExternalAdjacent (insert y (insert x (dsBall g a))) v x k b := by
        induction p with
        | refl h => exact .refl (mem_insert_of_mem _ h)
        | step _ he hz ih => exact .step ih he (mem_insert_of_mem _ hz)
      exact .step (p _ _ hroute) he (mem_insert _ _)
  constructor
  · intro x b y k hp he _ hy
    rcases transfer _ _ hp he hy with ⟨rfl,rfl,hxO⟩ | ⟨a,ha,hx',hy',hV,hroute⟩
    · exact ⟨1,.step (.refl hxO) he (fun h => hy (ds_cloud_subset_radius S hrg h)),by simp⟩
    · exact (ds_ball_pair_repair hd a r g _ _ hV
        (ds_cloud_ball_safe_around_center hQr hsep ha) hx' hy' hrg).1 _ hroute
  · intro x b y k hp he hy
    have he0 : dsOuterEdgeCost (∅ : Set (Lattice d)) = (fun _ _ => 1) := by
      funext x y
      simp [dsOuterEdgeCost]
    rw [he0]
    rcases transfer _ _ hp he hy with ⟨rfl,rfl,hxO⟩ | ⟨a,ha,hx',hy',hV,hroute⟩
    · have hyO : y ∉ dsCloud S r := fun h => hy (ds_cloud_subset_radius S hrg h)
      have heq : dsOuterEdgeCost (dsCloud S r) x y = 1 := by simp [dsOuterEdgeCost,hxO,hyO]
      exact ⟨1,by simpa [dsOuterEdgeCost] using
        (DSGraphRoute.step (.refl (mem_univ x) : DSGraphRoute ExternalAdjacent univ
          (fun _ _ => 1) x 0 x) he (mem_univ y)),by simp [heq]⟩
    · have h := (ds_ball_pair_repair hd a r g _ _ hV
        (ds_cloud_ball_safe_around_center hQr hsep ha) hx' hy' hrg).2 _ hroute
      exact h

theorem ds_annular_first_metric_portals {d : ℕ} (hd : 2 ≤ d)
    (Q : ℕ) (c g : ℕ → ℕ) (hrg : c 0 ≤ g 0)
    (hQ : 2*g 0+d ≤ Q) (hQr : d*(c 0+1)+c 0 ≤ Q)
    (s : SeedField d) :
    DSPortalPair (dsMetricPrefix Q c s 0) (dsMetricPrefix Q c s 1) (dsMetricPrefix Q g s 1)
      ((g 0-c 0)+4*(c 0+1)*(d+2)) (g 0-c 0) := by
  have he0 : dsMetricPrefix Q c s 0 = ∅ := by
    unfold dsMetricPrefix
    rw [ds_rawPrefix_zero,ds_fill_empty hd]
  rw [he0,ds_metricPrefix_one_eq_cloud Q hd c (by omega),ds_metricPrefix_one_eq_cloud Q hd g hQ]
  exact ds_first_cloud_portal_pair hd _ _ _ Q hrg hQ hQr
    (fun a ha b hb hn => ds_layer_zero_sep Q s ha hb hn)

#print axioms ds_first_cloud_portal_pair
#print axioms ds_annular_first_metric_portals
end SIR
