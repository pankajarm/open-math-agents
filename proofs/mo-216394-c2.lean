import OMAStatements.S_mo_216394_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_216394_c2

theorem OMA.solution : type_of% @OMA.S_mo_216394_c2.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp [X, Z]
  · intro a b c d
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := h (1, 0)
      simp [X, Z, mat] at h₁ h₂
      exact ⟨h₁.1, h₂.1.symm, h₁.2.trans (congrArg Neg.neg h₂.1.symm)⟩
    · rintro ⟨rfl, rfl, rfl⟩ v
      constructor <;> apply Prod.ext <;> simp only [mat, X, Z] <;> ring
  · intro s hs v
    apply Prod.ext
    · change s * (s * v.1 + s * v.2) + s * (s * v.1 + -s * v.2) = v.1
      calc
        _ = 2 * s ^ 2 * v.1 := by ring
        _ = v.1 := by rw [hs, one_mul]
    · change s * (s * v.1 + s * v.2) + -s * (s * v.1 + -s * v.2) = v.2
      calc
        _ = 2 * s ^ 2 * v.2 := by ring
        _ = v.2 := by rw [hs, one_mul]
