import OMAStatements.S_mo_487134_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_487134_c2

variable {R : Type} [CommRing R]

private theorem aux_id (z w : R) (n : ℕ) :
    (z-w)^2 * auxCoeff z w n =
      ((n:R)+1) * z^(n+2) - ((n:R)+2) * z^(n+1)*w + w^(n+2) := by
  induction n with
  | zero => simp [auxCoeff]; ring
  | succ n ih =>
    rw [auxCoeff]
    simp only [pow_succ, Nat.cast_succ] at ih ⊢
    linear_combination w * ih

private theorem cubic_id (z w : R) (n : ℕ) :
    (z-w)^3 * gegen z w n =
      ((n:R)+1) * (z^(n+3) - w^(n+3)) -
      ((n:R)+3) * (z*w) * (z^(n+1) - w^(n+1)) := by
  induction n with
  | zero => simp [gegen]; ring
  | succ n ih =>
    have hu := aux_id z w (n+1)
    rw [gegen]
    simp only [pow_succ, Nat.cast_succ] at ih hu ⊢
    linear_combination (z-w)*hu + w*ih

theorem OMA.solution : type_of% @OMA.S_mo_487134_c2.main := by
  intro R _ z w n
  have h := cubic_id z w n
  refine ⟨h, ?_⟩
  simp only [pow_succ] at h ⊢
  linear_combination (z-w)*h
