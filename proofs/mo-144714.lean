import OMAStatements.S_mo_144714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_144714.main := by
  intro G a c d q
  constructor
  · intro h g
    have k1 := h g 0 1
    simp [Prod.ext_iff] at k1
    obtain ⟨ha, hc⟩ := k1
    exact ⟨hc, by simpa [hc] using ha⟩
  · intro h g x y
    obtain ⟨hc, ha⟩ := h g
    simp [hc, ha, mul_assoc]
