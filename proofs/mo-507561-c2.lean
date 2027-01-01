import OMAStatements.S_mo_507561_c2
import Mathlib

namespace MO507561C2

open OMA.S_mo_507561_c2

theorem identity (t : ℤ) :
    A t ^ 8 + B t ^ 8 + C t ^ 4 = C (-t) ^ 4 + A (-t) ^ 8 + B (-t) ^ 8 := by
  simp only [A, B, C]
  ring

theorem wrong_at_one : A 1 ^ 8 + B 1 ^ 8 + C 1 ^ 4 ≠ D 1 ^ 4 + E 1 ^ 8 + F 1 ^ 8 := by
  simp only [A, B, C, D, E, F]
  norm_num

theorem at_two :
    (A 2, B 2, C 2, A (-2), B (-2), C (-2)) = (19370, -11180, 250204500, -4550, 18460, -320069100) := by
  simp only [A, B, C]
  norm_num

theorem at_three : (A 3, B 3, C 3, A (-3), B (-3), C (-3)) =
      (5120 * 27, -5120 * 8, 5120 ^ 2 * 665, -5120 * 15, 5120 * 28, -5120 ^ 2 * 559) := by
  simp only [A, B, C]
  norm_num

theorem small : (27 : ℤ) ^ 8 + 8 ^ 8 + 665 ^ 4 = 559 ^ 4 + 15 ^ 8 + 28 ^ 8 := by
  have h := identity 3
  rw [show A 3 = 5120 * 27 by simp only [A]; norm_num, show B 3 = -5120 * 8 by simp only [B]; norm_num,
    show C 3 = 5120 ^ 2 * 665 by simp only [C]; norm_num,
    show A (-3) = -5120 * 15 by simp only [A]; norm_num, show B (-3) = 5120 * 28 by simp only [B]; norm_num,
    show C (-3) = -5120 ^ 2 * 559 by simp only [C]; norm_num] at h
  have key : ((5120 : ℤ) ^ 8) * (27 ^ 8 + 8 ^ 8 + 665 ^ 4) =
      (5120 ^ 8) * (559 ^ 4 + 15 ^ 8 + 28 ^ 8) := by
    linear_combination h
  exact mul_left_cancel₀ (by norm_num) key

end MO507561C2

theorem OMA.solution : type_of% @OMA.S_mo_507561_c2.main :=
  ⟨MO507561C2.wrong_at_one, MO507561C2.identity, MO507561C2.at_two, MO507561C2.at_three,
    MO507561C2.small⟩
