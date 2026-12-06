import LSSSequentialKeyed

noncomputable section
open Classical Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SIR

theorem lss_frozen_mask_indep {d : ℕ} (r : lssKey d → unitInterval)
    (i : Lattice d) (a : lssPastField i) (I : Finset (Lattice d))
    (hI : I ⊆ lssPast i) (b : Lattice d → Set Bool) :
    lssKeyLaw r (lssKeyEvent ⟨i,a⟩ ∩ lssFrozenMask i a I b) =
      lssKeyLaw r (lssKeyEvent ⟨i,a⟩) * lssKeyLaw r (lssFrozenMask i a I b) := by
  let k : lssKey d := ⟨i,a⟩
  let y : SeedField d := lssFixPrefix i a
  let f (j : Lattice d) : lssKey d := ⟨j,lssPrefix j y⟩
  let J := I.image f
  have hk : k ∉ J := by
    intro hh
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
    have heq : j = i := congrArg Sigma.fst he
    have hh := lss_mem_past.mp (hI hj)
    exact (lt_irrefl (lssRank i)) (by simpa [heq] using hh)
  have hInd : iIndepFun (fun j (w : lssKeyField d) => w j) (lssKeyLaw r) :=
    iIndepFun_infinitePi (X := fun _ (x : Bool) => x) (fun _ => measurable_id)
  let U : Set (({k} : Finset (lssKey d)) → Bool) :=
    (fun w => w ⟨k,Finset.mem_singleton_self _⟩) ⁻¹' {true}
  let V : Set (J → Bool) :=
    {w | ∀ j (hj : j ∈ I), (y j || w ⟨f j,Finset.mem_image_of_mem f hj⟩) ∈ b j}
  have hU : MeasurableSet U := (measurable_pi_apply _) (measurableSet_singleton true)
  have hV : MeasurableSet V := by
    have h : V = ⋂ j, ⋂ hj : j ∈ I,
        (fun w : J → Bool => w ⟨f j,Finset.mem_image_of_mem f hj⟩) ⁻¹'
          {t | (y j || t) ∈ b j} := by
      ext w; simp [V]
    rw [h]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      (measurable_pi_apply _) MeasurableSet.of_discrete
  have hInd' := hInd.indepFun_finset {k} J (Finset.disjoint_singleton_left.mpr hk)
    (fun j => measurable_pi_apply j)
  exact hInd'.measure_inter_preimage_eq_mul U V hU hV

theorem lss_keyed_on_prefix {d : ℕ} (ν : Measure (SeedField d)) [IsProbabilityMeasure ν]
    (r : lssKey d → unitInterval) (p : ℝ)
    (i : Lattice d) (a : lssPastField i) (I : Finset (Lattice d)) (hI : I ⊆ lssPast i)
    (b : Lattice d → Set Bool)
    (hc : ν (lssPart i a true) + ENNReal.ofReal (r ⟨i,a⟩).val * ν (lssPart i a false) =
      ENNReal.ofReal p * ν (lssPrefixEvent i a)) :
    (ν.prod (lssKeyLaw r))
      (((lssPrefixEvent i a) ×ˢ univ) ∩
        (lssKeyLift ⁻¹' (lssSiteTrue i ∩ lssAllowed I b))) =
      ENNReal.ofReal p * (ν.prod (lssKeyLaw r))
        (((lssPrefixEvent i a) ×ˢ univ) ∩ (lssKeyLift ⁻¹' lssAllowed I b)) := by
  let E := lssPrefixEvent i a
  let B := lssFrozenMask i a I b
  let A := lssKeyEvent (⟨i,a⟩ : lssKey d)
  have hden : (E ×ˢ (univ : Set (lssKeyField d))) ∩ (lssKeyLift ⁻¹' lssAllowed I b) = E ×ˢ B := by
    ext yw
    constructor
    · intro h
      exact ⟨h.1.1,(lss_frozen_mask_apply hI b h.1.1 yw.2).mp h.2⟩
    · intro h
      exact ⟨⟨h.1,mem_univ _⟩,(lss_frozen_mask_apply hI b h.1 yw.2).mpr h.2⟩
  have hnum : (E ×ˢ (univ : Set (lssKeyField d))) ∩
      (lssKeyLift ⁻¹' (lssSiteTrue i ∩ lssAllowed I b)) =
    (lssPart i a true ×ˢ B) ∪ (lssPart i a false ×ˢ (A ∩ B)) := by
    ext yw
    constructor
    · intro h
      have hy : lssPrefix i yw.1 = a := h.1.1
      have hb := (lss_frozen_mask_apply hI b h.1.1 yw.2).mp h.2.2
      have ht : (yw.1 i || yw.2 ⟨i,a⟩) = true := by
        have hh : lssKeyLift yw i = true := h.2.1
        simpa [lssKeyLift,hy] using hh
      cases hi : yw.1 i with
      | true => exact Or.inl ⟨⟨hi,h.1.1⟩,hb⟩
      | false =>
        refine Or.inr ⟨⟨hi,h.1.1⟩,?_,hb⟩
        simpa [A,lssKeyEvent,hi] using ht
    · intro h
      rcases h with h | h
      · have hp : lssPrefix i yw.1 = a := h.1.2
        have hi : yw.1 i = true := h.1.1
        refine ⟨⟨h.1.2,mem_univ _⟩,?_,(lss_frozen_mask_apply hI b h.1.2 yw.2).mpr h.2⟩
        change lssKeyLift yw i = true
        simp [lssKeyLift,hi]
      · have hp : lssPrefix i yw.1 = a := h.1.2
        have hi : yw.2 ⟨i,a⟩ = true := h.2.1
        refine ⟨⟨h.1.2,mem_univ _⟩,?_,(lss_frozen_mask_apply hI b h.1.2 yw.2).mpr h.2.2⟩
        change lssKeyLift yw i = true
        simp [lssKeyLift,hp,hi]
  have hd : Disjoint (lssPart i a true ×ˢ B) (lssPart i a false ×ˢ (A ∩ B)) := by
    apply Set.disjoint_left.mpr
    intro yw h1 h0
    have hbad : true = false := (show yw.1 i = true from h1.1.1).symm.trans h0.1.1
    contradiction
  rw [hnum,hden,measure_union hd ((lssPart_measurable i a false).prod
      ((lssKeyEvent_measurable _).inter (lssFrozenMask_measurable _ _ _ _)))]
  simp only [Measure.prod_prod]
  rw [show lssKeyLaw r (A ∩ B) = lssKeyLaw r A * lssKeyLaw r B from
    lss_frozen_mask_indep r i a I hI b,
    show lssKeyLaw r A = ENNReal.ofReal (r ⟨i,a⟩).val from lssKeyLaw_mass _ _]
  rw [← mul_assoc,← add_mul,mul_comm (ν (lssPart i a false)),hc,mul_assoc]

theorem lss_prefix_partition_measure {d : ℕ} {W : Type} [MeasurableSpace W]
    (κ : Measure (SeedField d × W)) (i : Lattice d) {E : Set (SeedField d × W)}
    (hE : MeasurableSet E) :
    κ E = ∑ a : lssPastField i, κ (((lssPrefixEvent i a) ×ˢ univ) ∩ E) := by
  have he : E = ⋃ a : lssPastField i, ((lssPrefixEvent i a) ×ˢ univ) ∩ E := by
    ext yw
    refine ⟨fun h => mem_iUnion.mpr ⟨lssPrefix i yw.1,⟨rfl,mem_univ _⟩,h⟩,
      fun h => (mem_iUnion.mp h).choose_spec.2⟩
  have hd : Pairwise (Function.onFun Disjoint fun a : lssPastField i =>
      ((lssPrefixEvent i a) ×ˢ (univ : Set W)) ∩ E) := by
    intro a c hac
    apply Set.disjoint_left.mpr
    intro yw ha hc
    exact hac ((show lssPrefix i yw.1 = a from ha.1.1).symm.trans hc.1.1)
  have hm (a : lssPastField i) : MeasurableSet (((lssPrefixEvent i a) ×ˢ univ) ∩ E) :=
    ((lssPrefixEvent_measurable _ _).prod MeasurableSet.univ).inter hE
  conv_lhs => rw [he]
  rw [measure_iUnion hd hm,tsum_fintype]

#print axioms lss_keyed_on_prefix
#print axioms lss_prefix_partition_measure
end SIR
