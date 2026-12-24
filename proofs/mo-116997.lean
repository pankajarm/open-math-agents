import OMAStatements.S_mo_116997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116997.main := by
  intro L D hL d formula
  constructor
  · intro h
    by_contra! hd
    have hp : 0 < D - 12 * L := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (L / (D - 12 * L))
    have ha := (div_lt_iff₀ hp).mp hn
    have hb := h n
    rw [formula] at hb
    have hc : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n <;> simp <;> positivity
    have he := mul_nonneg hc hp.le
    linarith
  · intro hd n
    rw [formula]
    have hp : 0 ≤ 12 * L - D := sub_nonneg.mpr hd
    positivity
