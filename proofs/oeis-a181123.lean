import OMAStatements.S_oeis_a181123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  refine ⟨⟨13, by norm_num, 8, 7, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro z hz ⟨x, y, hy, hyx, h⟩
  have h3 : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
  have h' : y ^ 3 + z ^ 3 = x ^ 3 := by omega
  exact fermatLastTheoremThree y z x hy.ne' hz.ne' (lt_of_lt_of_le hy hyx).ne' h'
