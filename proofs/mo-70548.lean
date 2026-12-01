import OMAStatements.S_mo_70548
import Mathlib

def OMA.W71.sqIter : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => OMA.W71.sqIter k (a * a)

theorem OMA.W71.sqIter_eq (k a : ℕ) : OMA.W71.sqIter k a = a ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp [OMA.W71.sqIter]
  | succ k ih =>
    rw [OMA.W71.sqIter, ih, ← sq, ← pow_mul, pow_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_70548.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  unfold OMA.S_mo_70548.a
  rw [← OMA.W71.sqIter_eq, ← OMA.W71.sqIter_eq]
  interval_cases n
  all_goals rfl

