import OMAStatements.S_oeis_a227589_c2

open OMA.S_oeis_a227589_c2 PowerSeries

namespace OMA.P_oeis_a227589_c2

lemma powEven (m : ℕ) : ((-1 : ℤ)) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

lemma powOdd (m : ℕ) : ((-1 : ℤ)) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, pow_mul]
  norm_num

/-- The closed form at an even index, 2m with m >= 1. -/
lemma ce (m : ℕ) (hm : 1 ≤ m) : c (2 * m) = 2 * (m : ℤ) ^ 2 + 3 * m + 2 := by
  have key : ((2 * m : ℕ) : ℤ) ^ 2 + 3 * ((2 * m : ℕ) : ℤ) + 5 - (-1) ^ (2 * m)
      = (2 * (m : ℤ) ^ 2 + 3 * m + 2) * 2 := by
    rw [powEven]
    push_cast
    ring
  unfold c
  rw [if_neg (by omega : ¬ (2 * m = 0)), if_neg (by omega : ¬ (2 * m = 1)), key,
    Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- The closed form at an odd index, 2m+1 with m >= 1. -/
lemma co (m : ℕ) (hm : 1 ≤ m) : c (2 * m + 1) = 2 * (m : ℤ) ^ 2 + 5 * m + 5 := by
  have key : ((2 * m + 1 : ℕ) : ℤ) ^ 2 + 3 * ((2 * m + 1 : ℕ) : ℤ) + 5 - (-1) ^ (2 * m + 1)
      = (2 * (m : ℤ) ^ 2 + 5 * m + 5) * 2 := by
    rw [powOdd]
    push_cast
    ring
  unfold c
  rw [if_neg (by omega : ¬ (2 * m + 1 = 0)), if_neg (by omega : ¬ (2 * m + 1 = 1)), key,
    Int.mul_ediv_cancel _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- Barker's recurrence at every index above 5. -/
lemma recAll (n : ℕ) (hn : 5 < n) : c n = 2 * c (n - 1) - 2 * c (n - 3) + c (n - 4) := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ : (∃ k, n = 2 * (k + 3)) ∨ (∃ k, n = 2 * (k + 3) + 1) := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t - 3, by omega⟩
    · exact Or.inr ⟨t - 3, by omega⟩
  · rw [show 2 * (k + 3) - 1 = 2 * (k + 2) + 1 from by omega,
      show 2 * (k + 3) - 3 = 2 * (k + 1) + 1 from by omega,
      show 2 * (k + 3) - 4 = 2 * (k + 1) from by omega,
      ce (k + 3) (by omega), co (k + 2) (by omega), co (k + 1) (by omega), ce (k + 1) (by omega)]
    push_cast
    ring
  · rw [show 2 * (k + 3) + 1 - 1 = 2 * (k + 3) from by omega,
      show 2 * (k + 3) + 1 - 3 = 2 * (k + 2) from by omega,
      show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 from by omega,
      co (k + 3) (by omega), ce (k + 3) (by omega), ce (k + 2) (by omega), co (k + 1) (by omega)]
    push_cast
    ring

/-- The recurrence fails at 4 and at 5, with the defects printed in the numerator. -/
lemma sharp : c 4 - (2 * c 3 - 2 * c 1 + c 0) = -1 ∧ c 5 - (2 * c 4 - 2 * c 2 + c 1) = 1 := by
  constructor
  · decide
  · decide

/-- `c` reproduces the 54 printed terms. -/
lemma dataOK : ∀ n, n < 54 → c n = data.getD n 0 := by decide

/-- The generating function with the denominator (1-x)^3 (1+x). -/
lemma gfOK : mk c * ((1 - X) ^ 3 * (1 + X)) = X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 := by
  have hD : ((1 - X) ^ 3 * (1 + X) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 1 + X ^ 3 + X ^ 3 - X ^ 4 := by
    ring
  have hN : (X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 : ℤ⟦X⟧)
      = X ^ 5 - X ^ 4 - X ^ 2 + X ^ 1 + X ^ 1 + 1 := by
    ring
  have hexp : (mk c * (1 - X ^ 1 - X ^ 1 + X ^ 3 + X ^ 3 - X ^ 4) : ℤ⟦X⟧)
      = mk c * 1 - mk c * X ^ 1 - mk c * X ^ 1 + mk c * X ^ 3 + mk c * X ^ 3
        - mk c * X ^ 4 := by
    ring
  rw [hD, hN, hexp]
  ext n
  simp only [map_sub, map_add, mul_one, coeff_mk, coeff_mul_X_pow', coeff_X_pow, coeff_one]
  rcases lt_or_ge n 6 with hn | hn
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr := recAll (m + 6) (by omega)
    split_ifs <;> first | omega | exact (‹False›).elim

/-- The denominator as printed gives a false identity. -/
lemma gfBad : mk c * ((X - 1) ^ 3 * (X + 1)) ≠ X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 := by
  intro h
  have hneg : ((X - 1) ^ 3 * (X + 1) : ℤ⟦X⟧) = -((1 - X) ^ 3 * (1 + X)) := by
    ring
  rw [hneg, mul_neg, gfOK] at h
  have h0 := congrArg (coeff 0) h
  simp only [map_neg, map_sub, map_add, coeff_X_pow, coeff_one] at h0
  norm_num at h0

end OMA.P_oeis_a227589_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a227589_c2.main :=
  ⟨OMA.P_oeis_a227589_c2.dataOK, OMA.P_oeis_a227589_c2.recAll, OMA.P_oeis_a227589_c2.sharp,
    OMA.P_oeis_a227589_c2.gfOK, OMA.P_oeis_a227589_c2.gfBad⟩
