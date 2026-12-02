import OMAStatements.S_mo_439793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hnz : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, i ≠ j := ⟨i + 1, by omega⟩
    simpa using (hA i j hj).ne_zero 0
  have hinj : ∀ i j : Fin 4, i ≠ j → A.col i ≠ A.col j := by
    intro i j hij h
    have := (hA i j hij).injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  let c : Fin 4 → {x : Fin 2 → ZMod 2 // x ≠ 0} := fun i => ⟨A.col i, hnz i⟩
  have hc : Function.Injective c := by
    intro i j h
    by_contra hij
    exact hinj i j hij (congrArg Subtype.val h)
  have := Fintype.card_le_of_injective c hc
  have h3 : Fintype.card {x : Fin 2 → ZMod 2 // x ≠ 0} = 3 := by decide
  simp [h3] at this
