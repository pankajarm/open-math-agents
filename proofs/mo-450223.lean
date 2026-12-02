import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  have h3 : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    have : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : (u : F) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : F) ≠ 1 := by
    intro h1
    have : u = 1 := Units.val_eq_one.mp h1
    rw [this, orderOf_one] at hu
    norm_num at hu
  have hw : (u : F) ^ 2 + u + 1 = 0 := by
    have : ((u : F) - 1) * ((u : F) ^ 2 + u + 1) = 0 := by
      linear_combination hu3
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hu1
    · exact h0
  refine ⟨12 * (2 * u + 1), ?_⟩
  linear_combination (-576 : F) * hw
