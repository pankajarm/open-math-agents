import OMAStatements.S_mo_210237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  have key : ∀ (α : Type _) (z : α) (step : ℕ → α → α) (n : ℕ),
      (OMA.S_mo_210237.stepPair step)^[n] (0, z) = (n, Nat.rec z step n) := by
    intro α z step n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  refine ⟨fun α z step => ⟨rfl, fun n => by rw [key], fun n => by rw [key, key],
    fun n => by rw [key]⟩, fun α z step n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
