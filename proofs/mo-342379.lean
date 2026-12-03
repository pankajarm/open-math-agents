import OMAStatements.S_mo_342379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 h2 h3 h4 h5
  have e : (a * c) * (b * d) = (a * d) * (b * c) := by ring
  have p1 : (a * d) * (b * c) ≤ ε * ε := by
    calc (a * d) * (b * c) ≤ |(a * d) * (b * c)| := le_abs_self _
      _ = |a * d| * |b * c| := abs_mul _ _
      _ ≤ ε * ε := mul_le_mul h3 h4 (abs_nonneg _) h0
  rw [abs_le] at h2 h5
  nlinarith [h2, h5]
