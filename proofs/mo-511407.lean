import OMAStatements.S_mo_511407
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_511407 in
theorem OMA.solution : type_of% @OMA.S_mo_511407.main := by
  intro R _ N
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b
    simp only [rightAct, Derivation.leibniz, smul_eq_mul]
    ext <;> simp only <;> ring
  · intro x
    simp [rightAct]
  · intro x y a
    simp only [rightAct, Prod.fst_add, Prod.snd_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · intro x a b
    simp only [rightAct, map_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · intro a b x
    simp only [rightAct, leftAct]
    ext <;> simp only <;> ring
  · intro r a
    simp [rightAct, leftAct]
  · intro x a
    simp [rightAct, leftAct]
  · intro r s h
    simpa using congrArg Prod.fst h
  · intro r
    exact ⟨(0, r), rfl⟩
  · intro x
    constructor
    · intro h
      exact ⟨x.1, Prod.ext rfl h.symm⟩
    · rintro ⟨r, rfl⟩
      rfl
