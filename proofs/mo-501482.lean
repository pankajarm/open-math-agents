import OMAStatements.S_mo_501482
import Mathlib

open OMA.S_mo_501482 in
theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun a => (a, a.1 && a.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    revert h
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
  · refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · rintro a ⟨b1, b2⟩
      cases a <;> cases b1 <;> cases b2 <;> decide
    · rintro a ⟨⟨x, y⟩, z⟩
      cases a <;> cases x <;> cases y <;> cases z <;> decide
    · funext b
      cases b <;> rfl
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · rintro a ⟨b1, b2⟩
      cases a <;> cases b1 <;> cases b2 <;> decide
    · rintro a ⟨⟨x, y⟩, z⟩
      cases a <;> cases x <;> cases y <;> cases z <;> decide
    · funext b
      cases b <;> rfl
  · rintro ⟨-, l, r, hl, hr, he⟩
    have h1 : l (true, true) ≤ (true, true) := (hl _ _).2 le_rfl
    have h2 : (true, true) ≤ l (true, true) := (hl _ _).1 le_rfl
    have h3 : l (true, true) = (true, true) := le_antisymm h1 h2
    have h4 : r (true, true) ≤ ((true, true), false) := (hr _ _).2 le_rfl
    have h5 := congrFun he (true, true)
    simp only [Function.comp, id] at h5
    rw [← h5, h3] at h4
    exact absurd h4 (by decide)
