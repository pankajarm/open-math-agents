import OMAStatements.S_oeis_a179290_c2
import Mathlib.Init

open OMA.S_oeis_a179290_c2


private theorem monotoneLower (n a b : Nat) (h : a ≤ b) (p : lower n b) :
    lower n a := by
  dsimp [lower] at p ⊢
  have sq : a^2 ≤ b^2 := Nat.pow_le_pow_left h _
  refine ⟨Nat.le_trans sq p.1, Nat.le_trans p.2 ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  omega

private theorem verified : ∀ i : Fin 30,
    lower i.val (prefixValue i.val) ∧ ¬ lower i.val (prefixValue i.val + 1) := by
  unfold lower
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a179290_c2.main := by
  intro i q
  obtain ⟨yes,no⟩ := verified i
  constructor
  · intro h
    by_cases le : q ≤ prefixValue i.val
    · exact le
    · have gt : prefixValue i.val + 1 ≤ q := by omega
      exact False.elim (no (monotoneLower _ _ _ gt h))
  · intro h
    exact monotoneLower _ _ _ h yes
