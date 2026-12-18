import OMAStatements.S_mo_184826
import Mathlib.Tactic

open OMA.S_mo_184826 in
theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only [rel, invariants, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      linear_combination h
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      linear_combination h
  · intro R _ x z
    constructor
    · rintro ⟨⟨p1, p2⟩, h⟩
      simp only [invariants, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p2, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _ ε
    refine ⟨?_, ?_, ?_⟩
    · simp [mul2, ε]
    · simp [mul2, ε]
    · rintro ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, h1, h2, h3, h4⟩
      simp only [first, second, mul3, ε, Prod.mk.injEq] at h1 h2 h3 h4
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨-, rfl⟩ := h2
      have e3 := h3.2
      have e4 := h4.2
      simp at e3 e4
      rw [e3] at e4
      exact zero_ne_one e4
