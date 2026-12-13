import OMAStatements.S_mo_426275
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_426275.main := by
  classical
  intro X
  refine ⟨?_, fun _ => ?_⟩
  · rintro ⟨A, hA⟩
    rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact hA id (Or.inl h)
    · exact hA (fun _ => {x}) (Or.inr ⟨x, hx, rfl⟩)
  · refine ⟨fun A => if h : A.Nonempty then {h.some} else ∅, fun A hA => ?_⟩
    refine ⟨hA.some, ⟨hA.some_mem, by simp [hA]⟩, fun y hy => ?_⟩
    have := hy.2
    simp only [hA, dite_true] at this
    exact (Set.singleton_eq_singleton_iff.mp this).symm
