import DSRawScaleGeometry
import Mathlib.Data.ZMod.Basic

noncomputable section
open Classical Set
namespace SIR

abbrev DSGridStep (d : ℕ) := Fin d × Bool

def dsGridOpp {d : ℕ} (e : DSGridStep d) : DSGridStep d := (e.1,!e.2)

def dsGridIncrement {d : ℕ} (e : DSGridStep d) : ℤ := if e.2 then 1 else -1

def dsGridMove {d : ℕ} (x : Lattice d) (e : DSGridStep d) : Lattice d :=
  fun j => x j + if j = e.1 then dsGridIncrement e else 0

theorem ds_gridIncrement_opp {d : ℕ} (e : DSGridStep d) :
    dsGridIncrement (dsGridOpp e) = -dsGridIncrement e := by
  rcases e with ⟨i,b⟩
  cases b <;> simp [dsGridIncrement,dsGridOpp]

theorem ds_gridMove_opp {d : ℕ} (x : Lattice d) (e : DSGridStep d) :
    dsGridMove (dsGridMove x e) (dsGridOpp e) = x := by
  funext j
  by_cases hj : j = e.1
  · simp [dsGridMove,dsGridOpp,hj,ds_gridIncrement_opp]
    -- Simplification can unfold the opposite pair before rewriting the increment.
    rcases e with ⟨i,b⟩
    cases b <;> simp [dsGridIncrement,dsGridOpp]
  · simp [dsGridMove,dsGridOpp,hj]

theorem ds_gridMove_comm {d : ℕ} (x : Lattice d) (e f : DSGridStep d) :
    dsGridMove (dsGridMove x e) f = dsGridMove (dsGridMove x f) e := by
  funext j
  unfold dsGridMove
  abel

theorem ds_gridMove_adjacent {d : ℕ} (x : Lattice d) (e : DSGridStep d) :
    ExternalAdjacent x (dsGridMove x e) := by
  refine ⟨e.1,?_,fun j hj => by simp [dsGridMove,hj]⟩
  cases hb : e.2 <;> simp [dsGridMove,dsGridIncrement,hb,sub_eq_add_neg]

theorem ds_gridAdjacent_is_move {d : ℕ} (x y : Lattice d) (h : ExternalAdjacent x y) :
    ∃ e, dsGridMove x e = y := by
  obtain ⟨i,hi,hr⟩ := h
  rcases hi with hi | hi
  · refine ⟨(i,true),?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [dsGridMove,dsGridIncrement,hi]
    · simp [dsGridMove,dsGridIncrement,hj,hr j hj]
  · refine ⟨(i,false),?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp [dsGridMove,dsGridIncrement,hi,sub_eq_add_neg]
    · simp [dsGridMove,dsGridIncrement,hj,hr j hj]

def dsGridRun {d : ℕ} (x : Lattice d) (w : List (DSGridStep d)) : Lattice d :=
  match w with
  | [] => x
  | e::r => dsGridRun (dsGridMove x e) r

def dsGridWeight {d : ℕ} (W : Lattice d → DSGridStep d → ZMod 2)
    (x : Lattice d) (w : List (DSGridStep d)) : ZMod 2 :=
  match w with
  | [] => 0
  | e::r => W x e + dsGridWeight W (dsGridMove x e) r

theorem ds_gridRun_append {d : ℕ} (x : Lattice d) (w v : List (DSGridStep d)) :
    dsGridRun x (w ++ v) = dsGridRun (dsGridRun x w) v := by
  induction w generalizing x with
  | nil => rfl
  | cons a l ih => exact ih _

theorem ds_gridWeight_append {d : ℕ} (W : Lattice d → DSGridStep d → ZMod 2)
    (x : Lattice d) (w v : List (DSGridStep d)) :
    dsGridWeight W x (w ++ v) = dsGridWeight W x w + dsGridWeight W (dsGridRun x w) v := by
  induction w generalizing x with
  | nil => simp [dsGridWeight,dsGridRun]
  | cons a l ih => simp only [List.cons_append,dsGridWeight,dsGridRun,ih,add_assoc]

theorem ds_gridRun_perm {d : ℕ} {w v : List (DSGridStep d)} (h : w.Perm v)
    (x : Lattice d) : dsGridRun x w = dsGridRun x v := by
  induction h generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b l =>
    simp only [dsGridRun]
    rw [ds_gridMove_comm x a b]
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)

theorem ds_gridWeight_perm {d : ℕ} (W : Lattice d → DSGridStep d → ZMod 2)
    (hSquare : ∀ x a b, W x a + W (dsGridMove x a) b = W x b + W (dsGridMove x b) a)
    {w v : List (DSGridStep d)} (h : w.Perm v) (x : Lattice d) :
    dsGridWeight W x w = dsGridWeight W x v := by
  induction h generalizing x with
  | nil => rfl
  | cons a _ ih => simp only [dsGridWeight,ih]
  | swap a b l =>
    simp only [dsGridWeight,← add_assoc]
    rw [ds_gridMove_comm x a b,hSquare]
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)

theorem ds_gridMove_monotone_without_opp {d : ℕ} (x : Lattice d) (e f : DSGridStep d)
    (h : f ≠ dsGridOpp e) :
    if e.2 then x e.1 ≤ dsGridMove x f e.1 else dsGridMove x f e.1 ≤ x e.1 := by
  by_cases hi : f.1 = e.1
  · have he : f.2 = e.2 := by
      rcases e with ⟨i,b⟩
      rcases f with ⟨j,c⟩
      dsimp at hi
      subst j
      cases b <;> cases c <;> simp_all [dsGridOpp]
    cases hb : e.2 <;> simp [dsGridMove,hi,dsGridIncrement,he,hb]
  · have hn : e.1 ≠ f.1 := Ne.symm hi
    simp [dsGridMove,hn]
  
theorem ds_gridRun_monotone_without_opp {d : ℕ} (x : Lattice d) (e : DSGridStep d)
    (w : List (DSGridStep d)) (h : dsGridOpp e ∉ w) :
    if e.2 then x e.1 ≤ dsGridRun x w e.1 else dsGridRun x w e.1 ≤ x e.1 := by
  induction w generalizing x with
  | nil => simp [dsGridRun]
  | cons a w ih =>
    have ha : a ≠ dsGridOpp e := fun he => h (he ▸ List.mem_cons_self)
    have hr : dsGridOpp e ∉ w := fun hw => h (List.mem_cons_of_mem _ hw)
    have hs := ds_gridMove_monotone_without_opp x e a ha
    have ht := ih (dsGridMove x a) hr
    cases hb : e.2
    · simp only [hb,Bool.false_eq_true,ite_false,dsGridRun] at *
      exact ht.trans hs
    · simp only [hb,ite_true,dsGridRun] at *
      exact hs.trans ht

theorem ds_gridClosed_has_opp {d : ℕ} (x : Lattice d) (e : DSGridStep d)
    (r : List (DSGridStep d)) (h : dsGridRun x (e::r) = x) :
    dsGridOpp e ∈ r := by
  by_contra hn
  have hM := ds_gridRun_monotone_without_opp (dsGridMove x e) e r hn
  have he : dsGridRun (dsGridMove x e) r = x := h
  rw [he] at hM
  cases hb : e.2 <;> simp [dsGridMove,dsGridIncrement,hb] at hM

/-- A mod-two edge functional satisfying the elementary square identities
vanishes on every closed lattice walk. This isolates the combinatorial
topology used in the exterior-boundary lemma. -/
theorem ds_gridClosed_weight_zero {d : ℕ} (W : Lattice d → DSGridStep d → ZMod 2)
    (hSquare : ∀ x a b, W x a + W (dsGridMove x a) b = W x b + W (dsGridMove x b) a)
    (hOpp : ∀ x a, W x a + W (dsGridMove x a) (dsGridOpp a) = 0)
    (x : Lattice d) (w : List (DSGridStep d)) (hClosed : dsGridRun x w = x) :
    dsGridWeight W x w = 0 := by
  have main (n : ℕ) : ∀ (w : List (DSGridStep d)), w.length ≤ n →
      dsGridRun x w = x → dsGridWeight W x w = 0 := by
    induction n with
    | zero =>
      intro w hw _
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
      rw [he]
      rfl
    | succ n ih =>
      intro w hw hClosed
      cases w with
      | nil => rfl
      | cons e r =>
        have ho := ds_gridClosed_has_opp x e r hClosed
        obtain ⟨a,b,h⟩ := List.mem_iff_append.mp ho
        subst r
        have hp : (e :: (a ++ dsGridOpp e :: b)).Perm (e :: dsGridOpp e :: (a ++ b)) :=
          List.perm_middle.cons e
        have hg := ds_gridRun_perm hp x
        have hz : dsGridRun x (a ++ b) = x := by
          rw [hClosed,dsGridRun,dsGridRun,ds_gridMove_opp] at hg
          exact hg.symm
        rw [ds_gridWeight_perm W hSquare hp x]
        simp only [dsGridWeight,← add_assoc,hOpp,zero_add,ds_gridMove_opp]
        apply ih (a++b) _ hz
        simp at hw ⊢
        omega
  exact main _ w le_rfl hClosed

#print axioms ds_gridClosed_weight_zero
end SIR
