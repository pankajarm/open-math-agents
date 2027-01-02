import OMAStatements.S_mo_481043_c2
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

open OMA.S_mo_481043_c2

theorem OMA.solution : type_of% @OMA.S_mo_481043_c2.main := by
  intro X m hu hpos add T w hr hw
  have letter (a : Bool) (l : Word) (hl : FreeGroup.IsReduced l) :
      (prepend a l).head? = some (a,true) ↔ l.head? ≠ some (a,false) := by
    cases l with
    | nil => simp [prepend]
    | cons s l =>
      by_cases h : s = (a,false)
      · subst s
        cases l with
        | nil => simp [prepend]
        | cons t u =>
          have ht : t ≠ (a,true) := by
            intro he
            subst t
            have e : false = true := (FreeGroup.isReduced_cons_cons.mp hl).1 rfl
            contradiction
          simp [prepend, ht]
      · simp [prepend,h]
  have pre (a) : T a ⁻¹' cyl w a true = (cyl w a false)ᶜ := by
    ext x
    change (w (T a x)).head? = some (a,true) ↔ (w x).head? ≠ some (a,false)
    rw [hw]
    exact letter a _ (hr x)
  have complement (A : Set X) : m A + m Aᶜ = 1 := by
    rw [← add _ _ disjoint_compl_right, Set.union_compl_self, hu]
  let B := fun a => cyl w a true ∪ cyl w a false
  have splitB (a) : m (B a) = m (cyl w a true) + m (cyl w a false) := by
    apply add
    apply Set.disjoint_left.mpr
    intro x h k
    have he : some (a,true) = some (a,false) := Eq.trans (Eq.symm h) k
    simp at he
  have dis : Disjoint (B false) (B true) := by
    apply Set.disjoint_left.mpr
    intro x h k
    rcases h with h|h <;> rcases k with k|k <;>
      simp only [cyl, Set.mem_setOf_eq] at h k <;> rw [h] at k <;> simp at k
  have bound := complement (B false ∪ B true)
  rw [add _ _ dis] at bound
  obtain ⟨a,ha⟩ : ∃ a, m (B a) ≤ 1/2 := by
    by_contra! he
    linarith [he true, he false, hpos (B false ∪ B true)ᶜ]
  rw [splitB] at ha
  refine ⟨a, ?_⟩
  dsimp only
  rw [pre]
  have inc : m (cyl w a true) + 1/2 ≤ m (cyl w a false)ᶜ := by
    linarith [complement (cyl w a false)]
  exact ⟨inc, exists_rat_btwn (by linarith)⟩
