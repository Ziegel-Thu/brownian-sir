import DSOneScaleCapture

noncomputable section
open Classical Set
namespace SIR

theorem ds_redWalk_end {d : ℕ} {W : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk W x n y) : y ∈ W := by
  cases p <;> assumption

theorem ds_redWalk_append {d : ℕ} {W : Set (Lattice d)}
    {x y z : Lattice d} {n m : ℕ} (p : DSRedWalk W x n y) (q : DSRedWalk W y m z) :
    DSRedWalk W x (n+m) z := by
  induction q with
  | refl _ => simpa using p
  | step _ he hv ih => exact .step ih he hv

theorem ds_redWalk_reverse {d : ℕ} {W : Set (Lattice d)}
    {x y : Lattice d} {n : ℕ} (p : DSRedWalk W x n y) : DSRedWalk W y n x := by
  induction p with
  | refl hx => exact .refl hx
  | @step n u v p he hv ih =>
    simpa [Nat.add_comm] using ds_redWalk_append
      (DSRedWalk.step (DSRedWalk.refl hv) (ds_adjacent_symm he) (ds_redWalk_end p)) ih

/-- Exact cost for moving one coordinate along an interval within W. -/
theorem ds_redWalk_update {d : ℕ} {W : Set (Lattice d)} (x : Lattice d) (i : Fin d) (z : ℤ)
    (hf : ∀ w, min (x i) z ≤ w → w ≤ max (x i) z → Function.update x i w ∈ W) :
    DSRedWalk W x (z - x i).natAbs (Function.update x i z) := by
  have hp (w : ℤ) (hw : min (x i) z ≤ w) (hw' : w ≤ max (x i) z) :
      DSRedWalk W x (w - x i).natAbs (Function.update x i w) := by
    refine Int.inductionOn' (motive := fun w => min (x i) z ≤ w → w ≤ max (x i) z →
      DSRedWalk W x (w-x i).natAbs (Function.update x i w)) w (x i) ?_ ?_ ?_ hw hw'
    · intro _ _
      simpa using DSRedWalk.refl (show x ∈ W by simpa using hf (x i) (min_le_left ..) (le_max_left ..))
    · intro w hwx ih hw hw'
      by_cases hv : w < max (x i) z
      · have hwalk := ih ((min_le_left ..).trans hwx) hv.le
        have hstep : ExternalAdjacent (Function.update x i w) (Function.update x i (w+1)) :=
          ⟨i,Or.inl (by simp),fun j hj => by simp [Function.update_of_ne hj]⟩
        convert DSRedWalk.step hwalk hstep (hf (w+1) (by omega) (by omega)) using 1
        omega
      · omega
    · intro w hwx ih hw hw'
      have hwalk := ih (by omega) (hwx.trans (le_max_left ..))
      have hstep : ExternalAdjacent (Function.update x i w) (Function.update x i (w-1)) :=
        ⟨i,Or.inr (by simp),fun j hj => by simp [Function.update_of_ne hj]⟩
      convert DSRedWalk.step hwalk hstep (hf (w-1) hw (by omega)) using 1
      omega
  exact hp z (min_le_right ..) (le_max_right ..)

#print axioms ds_redWalk_reverse
#print axioms ds_redWalk_update
end SIR
