import OMAStatements.S_mo_284314_c2
import Mathlib.Init

open OMA.S_mo_284314_c2

theorem OMA.solution : type_of% @OMA.S_mo_284314_c2.main := by
  intro k l hk hl
  have criterion (m : Nat) : separates k l m ↔
      (l ≤ m ∧ m < k) ∨ (k ≤ m ∧ m < l) := by
    constructor
    · intro h
      have mixed := h true false
      simp [aboveCut] at mixed
      omega
    · intro h i j
      cases i <;> cases j <;> simp [aboveCut] <;> omega
  refine ⟨criterion,?_,?_⟩
  · constructor
    · rintro ⟨m,hm⟩
      have := (criterion m).mp hm
      omega
    · intro h
      by_cases e : k < l
      · exact ⟨k,(criterion k).mpr (Or.inr ⟨Nat.le_refl _,e⟩)⟩
      · exact ⟨l,(criterion l).mpr (Or.inl ⟨Nat.le_refl _,by omega⟩)⟩
  · intro m hm i j
    have := (criterion m).mp hm
    cases i <;> cases j <;> simp [aboveCut] <;> omega
