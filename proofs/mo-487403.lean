import OMAStatements.S_mo_487403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h2 : Real.arctan 2 = Real.pi / 2 - Real.arctan (1/2) := by
    rw [← Real.arctan_inv_of_pos (by norm_num)]; norm_num
  have h3 : Real.arctan 3 = Real.pi / 2 - Real.arctan (1/3) := by
    rw [← Real.arctan_inv_of_pos (by norm_num)]; norm_num
  have h7 : Real.arctan 7 = Real.pi / 2 - Real.arctan (1/7) := by
    rw [← Real.arctan_inv_of_pos (by norm_num)]; norm_num
  have hab : Real.arctan (1/2) + Real.arctan (1/3) = Real.pi / 4 := by
    rw [Real.arctan_add (by norm_num), ← Real.arctan_one]; norm_num
  have hbc : Real.arctan (1/3) + Real.arctan (1/7) = Real.arctan (1/2) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  rw [Real.arctan_one, h2, h3, h7]
  have ha : Real.arctan (1/2) = Real.arctan (1/3) + Real.arctan (1/7) := hbc.symm
  have hpi : Real.pi = 4 * (2 * Real.arctan (1/3) + Real.arctan (1/7)) := by linarith
  rw [hpi, ha]; ring
