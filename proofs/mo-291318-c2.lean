import OMAStatements.S_mo_291318_c2
import Mathlib.Data.Real.Basic

open OMA.S_mo_291318_c2

theorem OMA.solution : type_of% @OMA.S_mo_291318_c2.main := by
  intro A ae mean mass high zeroOne countable nonpos expected forget bounds
  have comparison (i n : ℕ) (x : Sample A) :
      0 < mass i x ↔ 0 < high i n x := by
    obtain ⟨c, C, hc, hC, lo, hi⟩ := bounds i n x
    constructor
    · intro h
      by_contra h'
      have hle : high i n x ≤ 0 := le_of_not_gt h'
      exact (not_lt_of_ge (hi.trans (mul_nonpos_of_nonneg_of_nonpos hC.le hle))) h
    · intro h
      exact lt_of_lt_of_le (mul_pos hc h) lo
  apply countable (fun i x => 0 < mass i x)
  intro i
  have hTail : Tail (fun x => mass i x ≤ 0) := by
    intro n x y hxy
    have h : 0 < mass i x ↔ 0 < mass i y := by
      rw [comparison i n x, comparison i n y, forget i n x y hxy]
    exact (not_lt.symm.trans (not_congr h)).trans not_lt
  rcases zeroOne _ hTail with h | h
  · exact (not_lt_of_ge (nonpos (mass i) h) (expected i)).elim
  · simpa only [not_le] using h
