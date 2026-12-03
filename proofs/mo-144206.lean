import OMAStatements.S_mo_144206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · ext <;> simp [OMA.S_mo_144206.eps]
  · intro x
    constructor
    · intro h
      have h1 := congrArg TrivSqZeroExt.snd h
      simp [OMA.S_mo_144206.eps] at h1
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      ext <;> simp [OMA.S_mo_144206.eps, h1]
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc]
      have : OMA.S_mo_144206.eps * OMA.S_mo_144206.eps = 0 := by
        ext <;> simp [OMA.S_mo_144206.eps]
      rw [this, zero_mul]
  · intro x hx h
    have h1 := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps, hx] at h1

