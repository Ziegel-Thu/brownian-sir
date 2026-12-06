import DSSSPBirth

noncomputable section
open Classical Set
namespace SIR

/-- Change time units without altering seed sets, colours, causal relation,
 ties or the set of occupied vertices. -/
def dsNormalize {d : ℕ} (h : ExternalSSPInput d) : ExternalSSPInput d where
  seeds := h.seeds
  r := 1
  ξ := h.ξ / h.r
  R x y := h.R x y / h.r
  B x y := h.B x y / h.r
  time x := (h.time x).map (· / h.r)
  blue := h.blue
  causal := h.causal

theorem ds_normalized_time_iff {d : ℕ} (h : ExternalSSPInput d) (x : Lattice d) (t : ℝ) :
    (dsNormalize h).time x = some t ↔
      ∃ u, h.time x = some u ∧ u / h.r = t := by
  change (h.time x).map (· / h.r) = some t ↔ _
  cases hx : h.time x <;> simp [hx]

theorem ds_normalized_time_from {d : ℕ} (h : ExternalSSPInput d) (x : Lattice d) {t : ℝ}
    (ht : h.time x = some t) : (dsNormalize h).time x = some (t / h.r) :=
  (ds_normalized_time_iff h x _).mpr ⟨t,ht,rfl⟩

theorem ds_normalized_arrives_iff {d : ℕ} (h : ExternalSSPInput d) (x y : Lattice d) (t : ℝ) :
    (dsNormalize h).arrives x y t ↔ ∃ u, h.arrives x y u ∧ u / h.r = t := by
  have hd : (dsNormalize h).delay x y = h.delay x y / h.r := by
    unfold ExternalSSPInput.delay
    by_cases hb : h.blue x <;> simp [dsNormalize,hb]
  constructor
  · rintro ⟨ha,v,hv,he⟩
    obtain ⟨w,hw,rfl⟩ := (ds_normalized_time_iff h x v).mp hv
    exact ⟨w+h.delay x y,⟨ha,w,hw,rfl⟩,by rw [add_div,← hd,← he]⟩
  · rintro ⟨u,⟨ha,v,hv,rfl⟩,rfl⟩
    exact ⟨ha,v/h.r,ds_normalized_time_from _ _ hv,by rw [hd,add_div]⟩

theorem ds_normalized_admissible {d : ℕ} {κ : ℝ} {S : Set (Lattice d)} {h : ExternalSSPInput d}
    (ha : ExternalSSPAdmissible κ S h) :
    ExternalSSPAdmissible κ S (dsNormalize h) := by
  obtain ⟨hs,hr,hξ,hκ,hclock,htime,h0,hcolor,harr,hpred,hblue,hwf,hc,hfin⟩ := ha
  have hprop (x y : Lattice d) :
      (dsNormalize h).blueProposal x y ↔ h.blueProposal x y := by
    change h.blue x ∧ h.B x y / h.r = h.ξ / h.r ↔ h.blue x ∧ h.B x y = h.ξ
    rw [div_left_inj' hr.ne']
  refine ⟨hs,zero_lt_one,?_,?_,?_,?_,?_,hcolor,?_,?_,?_,hwf,?_,?_⟩
  · change 1 < h.ξ / h.r
    exact (lt_div_iff₀ hr).mpr (by simpa only [one_mul] using hξ)
  · simpa [dsNormalize] using hκ
  · intro x y hy
    obtain ⟨hR,hR',hB,hB'⟩ := hclock x y hy
    exact ⟨div_nonneg hR hr.le,(div_le_one hr).mpr hR',div_nonneg hB hr.le,
      (div_le_div_iff_of_pos_right hr).mpr hB'⟩
  · intro x v hv
    obtain ⟨t,ht,rfl⟩ := (ds_normalized_time_iff h x v).mp hv
    exact div_nonneg (htime _ _ ht) hr.le
  · simpa only [zero_div] using ds_normalized_time_from h _ h0
  · intro x y t he
    obtain ⟨v,hv,rfl⟩ := (ds_normalized_arrives_iff h x y t).mp he
    obtain ⟨u,hu,hle⟩ := harr x y v hv
    exact ⟨u/h.r,ds_normalized_time_from _ _ hu,(div_le_div_iff_of_pos_right hr).mpr hle⟩
  · intro y t hn ht
    obtain ⟨u,hu,rfl⟩ := (ds_normalized_time_iff h y t).mp ht
    obtain ⟨x,hx⟩ := hpred y u hn hu
    exact ⟨x,(ds_normalized_arrives_iff h x y _).mpr ⟨u,hx,rfl⟩⟩
  · intro y t hn ht
    obtain ⟨u,hu,rfl⟩ := (ds_normalized_time_iff h y t).mp ht
    rw [show (dsNormalize h).blue y ↔ h.blue y from Iff.rfl,hblue y u hn hu]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨x,hx,hp⟩
      exact ⟨x,(ds_normalized_arrives_iff h x y _).mpr ⟨u,hx,rfl⟩,(hprop x y).mpr hp⟩
    · rintro ⟨x,hx,hp⟩
      obtain ⟨v,hv,he⟩ := (ds_normalized_arrives_iff h x y _).mp hx
      have he' : v = u := (div_left_inj' hr.ne').mp he
      exact ⟨x,he' ▸ hv,(hprop x y).mp hp⟩
  · intro x y t hn hy hx harr'
    obtain ⟨v,hv,rfl⟩ := (ds_normalized_time_iff h y t).mp hy
    obtain ⟨u,hu,he⟩ := (ds_normalized_time_iff h x _).mp hx
    obtain ⟨w,hw,hew⟩ := (ds_normalized_arrives_iff h x y _).mp harr'
    have hu' : u = v := (div_left_inj' hr.ne').mp he
    have hw' : w = v := (div_left_inj' hr.ne').mp hew
    exact hc x y v hn hv (hu' ▸ hu) (hw' ▸ hw)
  · intro T
    apply (hfin (T*h.r)).subset
    intro x hx
    obtain ⟨u,hu,hle⟩ := hx
    obtain ⟨v,hv,rfl⟩ := (ds_normalized_time_iff h x u).mp hu
    exact ⟨v,hv,(div_le_iff₀ hr).mp hle⟩

theorem ds_normalized_everBlue {d : ℕ} (h : ExternalSSPInput d) :
    (dsNormalize h).everBlue = h.everBlue := by
  ext x
  refine ⟨fun ⟨⟨t,ht⟩,hb⟩ => ?_,fun ⟨⟨u,hu⟩,hb⟩ => ?_⟩
  · obtain ⟨u,hu,_⟩ := (ds_normalized_time_iff h x t).mp ht
    exact ⟨⟨u,hu⟩,hb⟩
  · exact ⟨⟨u/h.r,ds_normalized_time_from _ _ hu⟩,hb⟩

#print axioms ds_normalized_admissible
#print axioms ds_normalized_everBlue
end SIR
