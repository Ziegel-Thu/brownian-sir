import DSAnnularSuccessorReduction
import DSGateRace

noncomputable section
open Classical Set
namespace SIR

theorem ds_restrict_restricted_without_blue_inlet {d : ℕ} {κ : ℝ}
    {S M D : Set (Lattice d)} {h : ExternalSSPInput d} {T : ℝ}
    (ha : DSRestrictedSSP κ S M h T) (hD : D ⊆ M)
    (hin : ∀ x ∈ M \ D, ∀ y ∈ D, ExternalAdjacent x y → x ∉ dsBlueAt h T) :
    DSRestrictedSSP κ (S ∩ D) D h T where
  red_clock_pos := ha.red_clock_pos
  blue_clock_slow := ha.blue_clock_slow
  ratio := ha.ratio
  clocks := ha.clocks
  time_nonneg := ha.time_nonneg
  first_arrival := fun x hx y hy t ht => ha.first_arrival x (hD hx) y (hD hy) t ht
  predecessor := by
    intro y hy t ht hyt
    rcases ha.predecessor y (hD hy) t ht hyt with ⟨_,x,hx,he⟩ | ⟨x,hx,he⟩
    · exact Or.inl ⟨hy,x,fun h => hx (hD h),he⟩
    · by_cases hxd : x ∈ D
      · exact Or.inr ⟨x,hxd,he⟩
      · exact Or.inl ⟨hy,x,hxd,he.1⟩
  blue_rule := by
    intro y hy t ht hyt
    rw [ha.blue_rule y (hD hy) t ht hyt]
    constructor
    · rintro (hs | ⟨x,hx,he,hxb⟩)
      · exact Or.inl ⟨hs,hy⟩
      · by_cases hxd : x ∈ D
        · exact Or.inr ⟨x,hxd,he,hxb⟩
        · have hnot := hin x ⟨hx,hxd⟩ y hy he.1
          obtain ⟨_,u,hxu,hut⟩ := he
          have hdelay : h.delay x y = h.ξ := by simp [ExternalSSPInput.delay,hxb.1,hxb.2]
          rw [hdelay] at hut
          exact (hnot ⟨hxb.1,u,by linarith [ha.red_clock_pos,ha.blue_clock_slow],hxu⟩).elim
    · rintro (⟨hs,_⟩ | ⟨x,hx,he,hxb⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨x,hD hx,he,hxb⟩
  causal_wf := ha.causal_wf
  simultaneous := fun x hx y hy t ht => ha.simultaneous x (hD hx) y (hD hy) t ht
  finite_time := fun t => (ha.finite_time t).subset (fun _ hx => ⟨hD hx.1,hx.2⟩)

#print axioms ds_restrict_restricted_without_blue_inlet
end SIR
