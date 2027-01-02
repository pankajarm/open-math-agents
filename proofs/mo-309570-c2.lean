import OMAStatements.S_mo_309570_c2
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange

open OMA.S_mo_309570_c2

private theorem everyTab {α : Type} (l : List α) (hl : ∀ a, a ∈ l)
    (n : Nat) (s : Fin n → α) : s ∈ tabs l n := by
  induction n with
  | zero =>
    rw [tabs,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [tabs]
    apply List.mem_flatMap.mpr
    refine ⟨s 0,hl _,List.mem_map.mpr ⟨fun i => s i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private theorem exhaustive (n m : Nat) (g : Table n m) : g ∈ allTables n m := by
  unfold allTables
  apply everyTab
  intro row
  apply everyTab
  rintro ⟨b,i,j⟩
  cases b <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_309570_c2.main := by
  intro n m v f
  refine ⟨exhaustive n m,?_,?_⟩
  · intro g h
    unfold search at h
    have checked := List.find?_some h
    exact of_decide_eq_true checked
  · unfold search
    rw [List.find?_isSome]
    constructor
    · rintro ⟨g,_,hg⟩
      exact ⟨g,of_decide_eq_true hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,exhaustive _ _ _,decide_eq_true hg⟩
