import OMAStatements.S_mo_303323
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_303323 in
theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A
    simp only [minor2]
    ring
  · intro n A hA i j hij
    have hij' : (i : ℕ) < j := hij
    simp only [minor2, twistedShift]
    by_cases hj : (j : ℕ) < n
    · have hi : (i : ℕ) < n := lt_trans hij' hj
      rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj]
      have := hA ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩
        (by show (i : ℕ) + 1 < (j : ℕ) + 1; omega)
      simpa [minor2] using this
    · have hi : (i : ℕ) < n := by have := j.isLt; omega
      rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj]
      have := hA 0 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
        (by show (0 : ℕ) < (i : ℕ) + 1; omega)
      simp only [minor2] at this
      nlinarith [this]
