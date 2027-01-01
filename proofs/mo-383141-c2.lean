import OMAStatements.S_mo_383141_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.NormNum

open OMA.S_mo_383141_c2

theorem OMA.solution : type_of% @OMA.S_mo_383141_c2.main := by
  intro F A E P Q hA hE hP hQ r
  have gap (k : Nat) (d : ℚ) (l : Nat)
      (lo : l^k < d.den) (hi : d.den < (l+1)^k)
      (y : ℝ) (e : (y/A)^k = (d : ℝ)) : y ≠ (r : ℝ) := by
    intro he
    rw [hA, he] at e
    have t : (r / (8/5)) ^ k = d := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact e
    have v := congrArg Rat.den t
    rw [Rat.den_pow] at v
    let b := (r / (8/5)).den
    change b ^ k = d.den at v
    by_cases h : b ≤ l
    · exact (not_le_of_gt lo) (v ▸ Nat.pow_le_pow_left h k)
    · have ge : l+1 ≤ b := by omega
      exact (not_le_of_gt hi) (v ▸ Nat.pow_le_pow_left ge k)
  refine ⟨gap 6 (5/32) 1 (by decide +kernel) (by decide +kernel) E ?_,
    gap 3 (5/32) 3 (by decide +kernel) (by decide +kernel) P ?_,
    gap 3 ((5/32)^2) 10 (by decide +kernel) (by decide +kernel) Q ?_⟩
  · push_cast
    exact hE
  · push_cast
    exact hP
  · push_cast
    exact hQ
