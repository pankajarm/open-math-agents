import OMAStatements.S_mo_336907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have hq : tr / n ≤ l / 4 := by
    rw [div_le_iff₀ hn]; nlinarith
  have hb : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    rw [show Real.sqrt l / 2 = Real.sqrt (l / 4) by
      rw [Real.sqrt_div' l (by norm_num : (0:ℝ) ≤ 4)]
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq
  have ht : Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := by linarith
  refine ⟨?_, ?_⟩
  · intro ω hω
    have : Real.sqrt l / 4 ≤ s ω := le_trans ht hω
    nlinarith
  · refine le_trans (MeasureTheory.measure_mono ?_) hμ
    intro ω hω
    change (s ω) ^ 2 < l / 16 at hω
    change s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)
    by_contra hc
    have hc : Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) < s ω := lt_of_not_ge hc
    have : Real.sqrt l / 4 ≤ s ω := le_trans ht hc.le
    nlinarith
