import OMAStatements.S_oeis_a019952
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019952.main) := by
  rintro ⟨a, b, -, -, ha1, hb1, -, -, -, -, -, -, -, -, -, h, -⟩
  have h1 := h 1 le_rfl
  rw [ha1, hb1] at h1
  have : OMA.S_oeis_a019952.digit 1 < 10 := Nat.mod_lt _ (by norm_num)
  omega
