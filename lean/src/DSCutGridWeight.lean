import DSOutsideBox

noncomputable section
open Classical Set
namespace SIR

def dsCutOutside {d : ℕ} (U : Set (Lattice d)) (x y : Lattice d) : Lattice d :=
  if x ∈ U then x else y

def dsCrossesCut {d : ℕ} (U : Set (Lattice d)) (x y : Lattice d) : Prop :=
  (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)

def dsExposedBoundary {d : ℕ} (U : Set (Lattice d)) : Set (Lattice d) :=
  {x ∈ U | ∃ y ∉ U, ExternalAdjacent x y}

def dsGridCutWeight {d : ℕ} (U V : Set (Lattice d)) (x : Lattice d) (a : DSGridStep d) : ZMod 2 :=
  if dsCrossesCut U x (dsGridMove x a) ∧ dsCutOutside U x (dsGridMove x a) ∈ V then 1 else 0

theorem ds_cutOutside_mem {d : ℕ} {U : Set (Lattice d)} {x y : Lattice d}
    (h : dsCrossesCut U x y) (he : ExternalAdjacent x y) :
    dsCutOutside U x y ∈ dsExposedBoundary U := by
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · simpa [dsCutOutside,hx] using (show x ∈ dsExposedBoundary U from ⟨hx,y,hy,he⟩)
  · simpa [dsCutOutside,hx] using (show y ∈ dsExposedBoundary U from ⟨hy,x,hx,ds_adjacent_symm he⟩)

theorem ds_gridCutWeight_opp {d : ℕ} (U V : Set (Lattice d)) (x : Lattice d) (a : DSGridStep d) :
    dsGridCutWeight U V x a + dsGridCutWeight U V (dsGridMove x a) (dsGridOpp a) = 0 := by
  unfold dsGridCutWeight
  rw [ds_gridMove_opp]
  by_cases hx : x ∈ U <;> by_cases hy : dsGridMove x a ∈ U <;>
    simp [dsCrossesCut,dsCutOutside,hx,hy] <;> split <;> decide

def dsSquareCorners {d : ℕ} (x : Lattice d) (a b : DSGridStep d) : Set (Lattice d) :=
  {x,dsGridMove x a,dsGridMove x b,dsGridMove (dsGridMove x a) b}

theorem ds_square_corners_star {d : ℕ} (x : Lattice d) (a b : DSGridStep d)
    (hne : a.1 ≠ b.1) {p q : Lattice d}
    (hp : p ∈ dsSquareCorners x a b) (hq : q ∈ dsSquareCorners x a b) :
    DSStarAdjacent p q := by
  intro j
  let D := if j = a.1 then dsGridIncrement a else if j = b.1 then dsGridIncrement b else 0
  have hin (v : Lattice d) (hv : v ∈ dsSquareCorners x a b) :
      v j = x j ∨ v j = x j + D := by
    simp only [dsSquareCorners,mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals
      by_cases ha : j = a.1 <;> by_cases hb : j = b.1
      · exact (hne (ha.symm.trans hb)).elim
      · simp [D,dsGridMove,ha,hb,hne,Ne.symm hne]
      · simp [D,dsGridMove,ha,hb,hne,Ne.symm hne]
      · simp [D,dsGridMove,ha,hb,hne,Ne.symm hne]
  have hD : -1 ≤ D ∧ D ≤ 1 := by
    dsimp only [D]
    split
    · cases h : a.2 <;> simp [dsGridIncrement,h]
    · split
      · cases h : b.2 <;> simp [dsGridIncrement,h]
      · omega
  change (p j - q j).natAbs ≤ 1
  rcases hin p hp with hp' | hp' <;> rcases hin q hq with hq' | hq' <;> omega

theorem ds_square_cut_weight
    {d : ℕ} (U : Set (Lattice d)) (root : Lattice d)
    (x : Lattice d) (a b : DSGridStep d) :
    let V := {y | DSPathIn DSStarAdjacent (dsExposedBoundary U) root y}
    dsGridCutWeight U V x a + dsGridCutWeight U V (dsGridMove x a) b =
      dsGridCutWeight U V x b + dsGridCutWeight U V (dsGridMove x b) a := by
  let V := {y | DSPathIn DSStarAdjacent (dsExposedBoundary U) root y}
  change dsGridCutWeight U V x a + dsGridCutWeight U V (dsGridMove x a) b =
    dsGridCutWeight U V x b + dsGridCutWeight U V (dsGridMove x b) a
  by_cases hne : a.1 = b.1
  · by_cases heq : a = b
    · rw [heq]
    · have h1 : b = dsGridOpp a := by
        rcases a with ⟨a,ha⟩
        rcases b with ⟨b,hb⟩
        dsimp at hne
        subst b
        cases ha <;> cases hb <;> simp_all [dsGridOpp]
      have h2 : a = dsGridOpp b := by
        rw [h1]
        rcases a with ⟨i,j⟩
        simp [dsGridOpp]
      rw [show dsGridCutWeight U V (dsGridMove x a) b =
        dsGridCutWeight U V (dsGridMove x a) (dsGridOpp a) from congrArg _ h1,
        ds_gridCutWeight_opp U V x a,
        show dsGridCutWeight U V (dsGridMove x b) a =
        dsGridCutWeight U V (dsGridMove x b) (dsGridOpp b) from congrArg _ h2,
        ds_gridCutWeight_opp U V x b]
  · let Q := dsSquareCorners x a b
    have hout (v w : Lattice d) (hv : v ∈ Q) (hw : w ∈ Q) :
        dsCutOutside U v w ∈ Q := by
      by_cases hp : v ∈ U
      · simpa [dsCutOutside,hp] using hv
      · simpa [dsCutOutside,hp] using hw
    have h0 : x ∈ Q := by simp [Q,dsSquareCorners]
    have hA : dsGridMove x a ∈ Q := by simp [Q,dsSquareCorners]
    have hB : dsGridMove x b ∈ Q := by simp [Q,dsSquareCorners]
    have hAB : dsGridMove (dsGridMove x a) b ∈ Q := by simp [Q,dsSquareCorners]
    have hBA : dsGridMove (dsGridMove x b) a ∈ Q := by rwa [ds_gridMove_comm]
    by_cases h : ∃ v ∈ Q, ∃ w ∈ Q, dsCrossesCut U v w ∧ dsCutOutside U v w ∈ V
    · obtain ⟨v,hv,w,hw,_,houtV⟩ := h
      let label (z : Lattice d) : ZMod 2 := if z ∈ U then 1 else 0
      have hsum (z : Lattice d) : label z + label z = 0 := by
        by_cases hz : z ∈ U <;> simp [label,hz] <;> decide
      have hlabel (y : Lattice d) (c : DSGridStep d)
          (hy : y ∈ Q) (hc : dsGridMove y c ∈ Q) :
          dsGridCutWeight U V y c = label y + label (dsGridMove y c) := by
        have hstar := ds_square_corners_star x a b hne (hout v w hv hw)
          (hout y _ hy hc)
        by_cases hcut : dsCrossesCut U y (dsGridMove y c)
        · have hcV : dsCutOutside U y (dsGridMove y c) ∈ V :=
            DSPathIn.step houtV hstar (ds_cutOutside_mem hcut (ds_gridMove_adjacent _ _))
          by_cases hp : y ∈ U <;> by_cases hn : dsGridMove y c ∈ U <;>
            simp_all [dsGridCutWeight,dsCrossesCut,label]
        · by_cases hp : y ∈ U <;> by_cases hn : dsGridMove y c ∈ U <;>
            simp_all [dsGridCutWeight,dsCrossesCut,label] <;> decide
      rw [hlabel x a h0 hA,hlabel (dsGridMove x a) b hA hAB,
        hlabel x b h0 hB,hlabel (dsGridMove x b) a hB hBA,ds_gridMove_comm x b a]
      calc
        _ = label x + (label (dsGridMove x a) + label (dsGridMove x a)) +
              label (dsGridMove (dsGridMove x a) b) := by abel
        _ = label x + (label (dsGridMove x b) + label (dsGridMove x b)) +
              label (dsGridMove (dsGridMove x a) b) := by rw [hsum,hsum]
        _ = _ := by abel
    · have hz (y : Lattice d) (c : DSGridStep d)
          (hy : y ∈ Q) (hc : dsGridMove y c ∈ Q) : dsGridCutWeight U V y c = 0 := by
        apply if_neg
        intro hh
        exact h ⟨y,hy,dsGridMove y c,hc,hh.1,hh.2⟩
      rw [hz x a h0 hA,hz (dsGridMove x a) b hA hAB,hz x b h0 hB,hz (dsGridMove x b) a hB hBA]

#print axioms ds_square_cut_weight
end SIR
