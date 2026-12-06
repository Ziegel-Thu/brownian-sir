import DSSSPNormalize

noncomputable section
open Classical Set
namespace SIR

/-- A finite segment of the genuine occupied configuration. Arrivals past
the cutoff are not asserted to agree with any altered future. -/
def dsPrefixInput {d : ℕ} (h : ExternalSSPInput d) (T : ℝ) (S : Set (Lattice d)) :
    ExternalSSPInput d :=
  { h with seeds := S,
           time := fun x => (h.time x).filter (fun t => decide (t ≤ T)) }

theorem ds_prefix_time_iff {d : ℕ} (h : ExternalSSPInput d) (T : ℝ) (S : Set (Lattice d))
    (x : Lattice d) (t : ℝ) :
    (dsPrefixInput h T S).time x = some t ↔ h.time x = some t ∧ t ≤ T := by
  unfold dsPrefixInput
  cases hx : h.time x <;> simp [hx]

theorem ds_prefix_arrives_iff {d : ℕ} (h : ExternalSSPInput d) (T : ℝ) (S : Set (Lattice d))
    (hclock : ∀ x y, ExternalAdjacent x y → 0 ≤ h.delay x y)
    (x y : Lattice d) (t : ℝ) (ht : t ≤ T) :
    (dsPrefixInput h T S).arrives x y t ↔ h.arrives x y t := by
  have hd : (dsPrefixInput h T S).delay x y = h.delay x y := rfl
  constructor
  · rintro ⟨hxy,w,hw,he⟩
    exact ⟨hxy,w,((ds_prefix_time_iff h T S x w).mp hw).1,he.trans (congrArg (w+·) hd)⟩
  · rintro ⟨hxy,w,hw,he⟩
    have hwT : w ≤ T := by linarith [hclock x y hxy]
    exact ⟨hxy,w,(ds_prefix_time_iff h T S x w).mpr ⟨hw,hwT⟩,
      he.trans (congrArg (w+·) hd.symm)⟩

/-- All arrived sites have a finite set of true seed witnesses. If every seed
has a layer, a single maximum layer captures every seed seen before T. -/
theorem ds_finitePrefix_seed_scale_bound {d : ℕ} {κ : ℝ} {S : Set (Lattice d)}
    {h : ExternalSSPInput d} (ha : ExternalSSPAdmissible κ S h)
    (N : ℕ → Lattice d → Finset (Lattice d)) (hAll : DSAllCarved N S) (T : ℝ) :
    ∃ K : ℕ, ∀ x ∈ S, (∃ t, h.time x = some t ∧ t ≤ T) →
      ∃ n ≤ K, x ∈ dsLayer N S n := by
  have hF : {x | ∃ t, h.time x = some t ∧ t ≤ T}.Finite := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hf⟩ := ha
    exact hf T
  let F := hF.toFinset.filter (fun x => x ∈ S)
  have hF' (x : F) : ∃ n, x.val ∈ dsLayer N S n :=
    ds_layer_first_exits N S hAll x.val (Finset.mem_filter.mp x.property).2
  let f (x : F) := (hF' x).choose
  let K := Finset.univ.sup f
  refine ⟨K,fun x hx hy => ?_⟩
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hF.mem_toFinset.mpr hy,hx⟩
  let z : F := ⟨x,hxF⟩
  exact ⟨f z, Finset.le_sup (Finset.mem_univ z : z ∈ Finset.univ), (hF' z).choose_spec⟩

#print axioms ds_prefix_arrives_iff
#print axioms ds_finitePrefix_seed_scale_bound
end SIR
