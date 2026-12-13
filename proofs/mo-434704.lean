import OMAStatements.S_mo_434704
import Mathlib

-- Credit: @pankajarm


open OMA.S_mo_434704 in
theorem x216b_entry (R : Type) [Ring R] (n k : ℕ) (i j : Fin n) :
    ((subregularJordan R n) ^ k) i j =
      if i.1 + k = j.1 ∧ (k = 0 ∨ j.1 < n - 1) then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have : i.1 ≠ j.1 := fun e => h (Fin.ext e)
      simp [h, this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [subregularJordan, Matrix.of_apply]
    by_cases h : i.1 + k + 1 = j.1 ∧ j.1 < n - 1
    · have hl : i.1 + k < n := by omega
      rw [Finset.sum_eq_single ⟨i.1 + k, hl⟩]
      · simp only
        split_ifs <;> simp_all <;> omega
      · intro l _ hne
        have : l.1 ≠ i.1 + k := fun e => hne (Fin.ext e)
        rw [if_neg (by omega)]; simp
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : i.1 + k = l.1
      · rw [if_neg (show ¬ (l.1 + 1 = j.1 ∧ j.1 < n - 1) by omega)]; simp
      · rw [if_neg (by omega)]; simp

open OMA.S_mo_434704 in
theorem OMA.solution : type_of% @OMA.S_mo_434704.main := by
  intro R _ _ n hn
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [x216b_entry]
    simp only [Matrix.zero_apply]
    rw [if_neg (by omega)]
  · unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro i _
    simp [Matrix.diag, subregularJordan]
  · intro h3 hz
    have := congrFun (congrFun hz ⟨0, by omega⟩) ⟨n - 2, by omega⟩
    rw [x216b_entry] at this
    simp only [Matrix.zero_apply] at this
    rw [if_pos ⟨by simp, Or.inr (by omega)⟩] at this
    exact one_ne_zero this
