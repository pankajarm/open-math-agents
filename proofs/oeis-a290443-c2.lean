import OMAStatements.S_oeis_a290443_c2
import Mathlib

namespace OMA.P_oeis_a290443_c2
open OMA.S_oeis_a290443_c2

/-- The ratio recurrence of the Catalan numbers. -/
lemma cat_step (m : ℕ) : ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * catalan m := by
  have h1 := succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 := succ_mul_catalan_eq_centralBinom m
  have h3 := Nat.succ_mul_centralBinom_succ m
  have h1' : ((m : ℚ) + 1 + 1) * (catalan (m + 1) : ℚ) = (Nat.centralBinom (m + 1) : ℚ) := by
    exact_mod_cast h1
  have h2' : ((m : ℚ) + 1) * (catalan m : ℚ) = (Nat.centralBinom m : ℚ) := by exact_mod_cast h2
  have h3' : ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * Nat.centralBinom m := by
    exact_mod_cast h3
  have hpos : ((m : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  linear_combination ((m : ℚ) + 1) * h1' + h3' - 2 * (2 * (m : ℚ) + 1) * h2'

lemma motz_step (k : ℕ) :
    ((k : ℚ) + 4) * motzkin (k + 2) = (2 * (k : ℚ) + 5) * motzkin (k + 1) + 3 * ((k : ℚ) + 1) * motzkin k := by
  rw [motzkin]
  have : ((k : ℚ) + 4) ≠ 0 := by positivity
  field_simp

theorem main' : ∀ n : ℕ, 2 ≤ n →
    (n : ℚ)*((n : ℚ)+1)^2*a n - 2*(n : ℚ)*(2*(n : ℚ)-1)^2*a (n-1)
      - 12*((n : ℚ)-2)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0 := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with h2 | h3
  · subst h2
    norm_num [a, motzkin, catalan_two, catalan_one]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold a
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  have c1 := cat_step (k + 2)
  have c2 := cat_step (k + 1)
  have hM := motz_step k
  push_cast at c1 c2 ⊢
  linear_combination (((k : ℚ) + 3) * ((k : ℚ) + 4) * motzkin (k + 2)) * c1
    + (2 * ((k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (catalan (k + 2) : ℚ)) * hM
    + (6 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 5) * motzkin k) * c2

end OMA.P_oeis_a290443_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a290443_c2.main :=
  OMA.P_oeis_a290443_c2.main'
