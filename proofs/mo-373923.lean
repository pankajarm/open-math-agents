import OMAStatements.S_mo_373923
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373923.main) := by
  intro H
  obtain ⟨P, hP, hh, -⟩ := H ℚ ⊤ 1 (by rw [Ideal.height_top]; exact ENat.natCast_lt_top 1)
  have hb : P = ⊥ := by
    rcases Ideal.eq_bot_or_top P with h | h
    · exact h
    · exact absurd h hP.ne_top
  subst hb
  have : (⊥ : Ideal ℚ).height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr rfl
  rw [this] at hh
  exact absurd hh (by norm_num)
