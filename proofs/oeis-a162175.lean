import OMAStatements.S_oeis_a162175
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_oeis_a162175

theorem w5_bound (n : ℕ) (h : IsClassifiedByWeight n) :
    (primeGap n : ℝ) ≤ Real.sqrt (reducedPrime n : ℝ) - 1 := by
  obtain ⟨hpos, w, hgw, hwd, -, hwle⟩ := h
  have hw0 : 0 < w := by omega
  have hww : w * w ≤ reducedPrime n := by
    have := (Nat.le_div_iff_mul_le hw0).1 hwle
    exact this
  have h1 : ((primeGap n : ℕ) : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hgw
  have h2 : (w : ℝ) ≤ Real.sqrt (reducedPrime n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : ((w * w : ℕ) : ℝ) ≤ (reducedPrime n : ℝ) := by exact_mod_cast hww
    push_cast at this; nlinarith
  linarith

end OMA.S_oeis_a162175

theorem OMA.solution : type_of% @OMA.S_oeis_a162175.main := OMA.S_oeis_a162175.w5_bound
