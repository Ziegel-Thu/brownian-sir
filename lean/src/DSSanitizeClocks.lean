import DSRestrictedSSP

noncomputable section
open Classical Set
namespace SIR

/-- The only zero delays that must be kept are actual simultaneous
first arrivals into a non-source site. -/
def dsKeepZero {d : ℕ} (h : ExternalSSPInput d) (x y : Lattice d) : Prop :=
  ExternalAdjacent x y ∧ y ≠ 0 ∧ ∃ t, h.time x = some t ∧ h.time y = some t

def dsRepairDelay (v cap : ℝ) (keep : Prop) : ℝ :=
  if v = 0 ∧ ¬ keep then cap else v

def dsSanitizeClocks {d : ℕ} (h : ExternalSSPInput d) : ExternalSSPInput d :=
  { h with
    R := fun x y => if h.blue x then h.r else dsRepairDelay (h.R x y) h.r (dsKeepZero h x y)
    B := fun x y => if h.blue x then dsRepairDelay (h.B x y) h.ξ (dsKeepZero h x y) else h.ξ }

theorem ds_repair_delay_ge (v cap : ℝ) (keep : Prop) (hcap : 0 ≤ cap) :
    v ≤ dsRepairDelay v cap keep := by
  unfold dsRepairDelay
  split
  · next h => rwa [h.1]
  · exact le_rfl

theorem ds_repair_delay_le (v cap : ℝ) (keep : Prop) (h : v ≤ cap) :
    dsRepairDelay v cap keep ≤ cap := by
  unfold dsRepairDelay
  split
  · exact le_rfl
  · exact h

theorem ds_sanitize_delay {d : ℕ} (h : ExternalSSPInput d) (x y : Lattice d) :
    (dsSanitizeClocks h).delay x y =
      dsRepairDelay (h.delay x y) (if h.blue x then h.ξ else h.r) (dsKeepZero h x y) := by
  by_cases hb : h.blue x <;> simp [ExternalSSPInput.delay,dsSanitizeClocks,hb]

theorem ds_sanitize_delay_ge {d : ℕ} {h : ExternalSSPInput d}
    (hr : 0 < h.r) (hξ : h.r < h.ξ) (x y : Lattice d) :
    h.delay x y ≤ (dsSanitizeClocks h).delay x y := by
  rw [ds_sanitize_delay]
  exact ds_repair_delay_ge _ _ _ (by split <;> linarith)

theorem ds_sanitize_keeps_first {d : ℕ} {h : ExternalSSPInput d}
    {x y : Lattice d} {t : ℝ} (hy : y ≠ 0) (hyt : h.time y = some t)
    (ha : h.arrives x y t) :
    (dsSanitizeClocks h).delay x y = h.delay x y := by
  rw [ds_sanitize_delay,dsRepairDelay]
  split
  · next hz =>
    exfalso
    apply hz.2
    obtain ⟨hxy,u,hu,he⟩ := ha
    rw [hz.1,add_zero] at he
    exact ⟨hxy,hy,u,hu,he ▸ hyt⟩
  · rfl

theorem ds_sanitize_blueProposal_of_active_delay_same {d : ℕ} {h : ExternalSSPInput d}
    (x y : Lattice d) (hs : (dsSanitizeClocks h).delay x y = h.delay x y) :
    (dsSanitizeClocks h).blueProposal x y ↔ h.blueProposal x y := by
  by_cases hb : h.blue x
  · have he : (dsSanitizeClocks h).B x y = h.B x y := by
      simpa [ExternalSSPInput.delay,dsSanitizeClocks,hb] using hs
    change h.blue x ∧ (dsSanitizeClocks h).B x y = h.ξ ↔ h.blue x ∧ h.B x y = h.ξ
    rw [he]
  · change h.blue x ∧ _ ↔ h.blue x ∧ _
    simp [hb]

theorem ds_sanitize_admissible {d : ℕ} {κ : ℝ} {S : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h) :
    ExternalSSPAdmissible κ S (dsSanitizeClocks h) := by
  rcases ha with ⟨hseed,hr,hξ,hκ,hclock,ht,h0,hb0,harr,hpred,hblue,hwf,hcausal,hfinite⟩
  have hξ0 : 0 < h.ξ := hr.trans hξ
  have hle (x y : Lattice d) := ds_sanitize_delay_ge hr hξ x y
  have hnew (x y : Lattice d) (t : ℝ) (hy : y ≠ 0) (hyt : h.time y = some t) :
      (dsSanitizeClocks h).arrives x y t ↔ h.arrives x y t := by
    constructor
    · rintro ⟨hxy,u,hu,he⟩
      have he' : t = u + (dsSanitizeClocks h).delay x y := he
      obtain ⟨v,hv,hvle⟩ := harr x y (u+h.delay x y) ⟨hxy,u,hu,rfl⟩
      have hv' : v = t := Option.some.inj (hv.symm.trans hyt)
      exact ⟨hxy,u,hu,by linarith [hle x y]⟩
    · intro hs
      have hsame := ds_sanitize_keeps_first (h := h) hy hyt hs
      obtain ⟨hxy,u,hu,he⟩ := hs
      exact ⟨hxy,u,hu,by rw [hsame]; exact he⟩
  refine ⟨hseed,hr,hξ,hκ,?_,ht,h0,hb0,?_,?_,?_,hwf,?_,hfinite⟩
  · intro x y ha
    obtain ⟨hrlow,hrhigh,hblow,hbhigh⟩ := hclock x y ha
    have hR := ds_repair_delay_ge (h.R x y) h.r (dsKeepZero h x y) hr.le
    have hB := ds_repair_delay_ge (h.B x y) h.ξ (dsKeepZero h x y) hξ0.le
    by_cases hb : h.blue x
    · simpa [dsSanitizeClocks,hb] using
        (⟨hr.le,le_rfl,hblow.trans hB,ds_repair_delay_le _ _ _ hbhigh⟩ :
          0 ≤ h.r ∧ h.r ≤ h.r ∧ 0 ≤ dsRepairDelay (h.B x y) h.ξ (dsKeepZero h x y) ∧
          dsRepairDelay (h.B x y) h.ξ (dsKeepZero h x y) ≤ h.ξ)
    · simpa [dsSanitizeClocks,hb] using
        (⟨hrlow.trans hR,ds_repair_delay_le _ _ _ hrhigh,hξ0.le,le_rfl⟩ :
          0 ≤ dsRepairDelay (h.R x y) h.r (dsKeepZero h x y) ∧
          dsRepairDelay (h.R x y) h.r (dsKeepZero h x y) ≤ h.r ∧ 0 ≤ h.ξ ∧ h.ξ ≤ h.ξ)
  · rintro x y t ⟨hxy,u,hu,he⟩
    obtain ⟨v,hv,hvle⟩ := harr x y (u+h.delay x y) ⟨hxy,u,hu,rfl⟩
    exact ⟨v,hv,by linarith [hle x y]⟩
  · intro y t hy hyt
    obtain ⟨x,hxa⟩ := hpred y t hy hyt
    exact ⟨x,(hnew x y t hy hyt).mpr hxa⟩
  · intro y t hy hyt
    change h.blue y ↔ y ∈ S ∨ ∃ x, (dsSanitizeClocks h).arrives x y t ∧
      (dsSanitizeClocks h).blueProposal x y
    rw [hblue y t hy hyt]
    apply or_congr Iff.rfl
    apply exists_congr
    intro x
    constructor
    · rintro ⟨hxa,hxb⟩
      exact ⟨(hnew x y t hy hyt).mpr hxa,
        (ds_sanitize_blueProposal_of_active_delay_same (h := h) x y (ds_sanitize_keeps_first (h := h) hy hyt hxa)).mpr hxb⟩
    · rintro ⟨hxa,hxb⟩
      have hxa' := (hnew x y t hy hyt).mp hxa
      exact ⟨hxa',(ds_sanitize_blueProposal_of_active_delay_same (h := h) x y
        (ds_sanitize_keeps_first (h := h) hy hyt hxa')).mp hxb⟩
  · intro x y t hy hyt hxt hxa
    exact hcausal x y t hy hyt hxt ((hnew x y t hy hyt).mp hxa)

theorem ds_sanitize_zero_clock_wf {d : ℕ} {κ : ℝ} {S : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h) :
    WellFounded (fun x y => ExternalAdjacent x y ∧
      ((dsSanitizeClocks h).R x y = 0 ∨ (dsSanitizeClocks h).B x y = 0)) := by
  rcases ha with ⟨_,hr,hξ,_,_,_,_,_,_,_,_,hwf,hcausal,_⟩
  have hξ0 : 0 < h.ξ := hr.trans hξ
  apply Subrelation.wf ?_ hwf
  intro x y hz
  have hK : dsKeepZero h x y := by
    have hK' (v cap : ℝ) (hc : 0 < cap) (hh : dsRepairDelay v cap (dsKeepZero h x y) = 0) :
        dsKeepZero h x y := by
      by_contra hnot
      by_cases hv : v = 0
      · exact hc.ne' (by simpa [dsRepairDelay,hv,hnot] using hh)
      · exact hv (by simpa [dsRepairDelay,hv] using hh)
    by_cases hb : h.blue x
    · have hh : dsRepairDelay (h.B x y) h.ξ (dsKeepZero h x y) = 0 := by
        simpa [dsSanitizeClocks,hb,hr.ne'] using hz.2
      exact hK' _ _ hξ0 hh
    · have hh : dsRepairDelay (h.R x y) h.r (dsKeepZero h x y) = 0 := by
        simpa [dsSanitizeClocks,hb,hξ0.ne'] using hz.2
      exact hK' _ _ hr hh
  obtain ⟨hxy,hy,t,hxt,hyt⟩ := hK
  have hd (v cap : ℝ) (hh : dsRepairDelay v cap (dsKeepZero h x y) = 0) : v = 0 := by
    have hk : dsKeepZero h x y := ⟨hxy,hy,t,hxt,hyt⟩
    simpa [dsRepairDelay,hk] using hh
  have hzero : h.delay x y = 0 := by
    by_cases hb : h.blue x
    · have hh : dsRepairDelay (h.B x y) h.ξ (dsKeepZero h x y) = 0 := by
        simpa [dsSanitizeClocks,hb,hr.ne'] using hz.2
      simpa [ExternalSSPInput.delay,hb] using hd _ _ hh
    · have hh : dsRepairDelay (h.R x y) h.r (dsKeepZero h x y) = 0 := by
        simpa [dsSanitizeClocks,hb,hξ0.ne'] using hz.2
      simpa [ExternalSSPInput.delay,hb] using hd _ _ hh
  exact hcausal x y t hy hyt hxt ⟨hxy,t,hxt,by rw [hzero,add_zero]⟩

theorem ds_sanitize_everBlue {d : ℕ} (h : ExternalSSPInput d) :
    (dsSanitizeClocks h).everBlue = h.everBlue := rfl

#print axioms ds_sanitize_admissible
#print axioms ds_sanitize_zero_clock_wf
#print axioms ds_sanitize_everBlue
end SIR
