import OMAStatements.S_mo_295615
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro k _ _ x
    constructor
    · intro h
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have h3 : (x - 1) ^ 3 = 0 := by
        rw [sub_pow_char x 1, one_pow, h, sub_self]
      exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h3)
    · rintro rfl; simp
  · intro a b g s ha hb hg hs
    subst hb hg hs
    have : a = 1 := by omega
    subst this
    decide
