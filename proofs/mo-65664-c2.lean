import OMAStatements.S_mo_65664_c2
import Mathlib

namespace X3_65664

theorem intSq (n : ℤ) : 0 ≤ n ↔ ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  constructor
  · intro h
    obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg h
    rw [← this, ← e]
    push_cast
    ring
  · rintro ⟨a, b, c, d, rfl⟩
    positivity

theorem ratSq (q : ℚ) : 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  constructor
  · intro h
    have hn : 0 ≤ q.num * (q.den : ℤ) := mul_nonneg (Rat.num_nonneg.mpr h) (by positivity)
    obtain ⟨a, b, c, d, e⟩ := (intSq _).mp hn
    have hd : (q.den : ℚ) ≠ 0 := by positivity
    refine ⟨a / q.den, b / q.den, c / q.den, d / q.den, ?_⟩
    have e' : (q.num : ℚ) * q.den = (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by exact_mod_cast e
    have hq : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    conv_lhs => rw [hq]
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, ← e']
    field_simp
  · rintro ⟨a, b, c, d, rfl⟩
    positivity

end X3_65664

theorem OMA.solution : type_of% @OMA.S_mo_65664_c2.main := by
  refine ⟨X3_65664.ratSq, X3_65664.intSq, ?_, ?_⟩
  · intro q
    exact ⟨q.num, q.den, by exact_mod_cast q.den_nz, (Rat.num_div_den q).symm⟩
  · intro a b c d hb hd
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_div_iff hb' hd']
      constructor
      · intro h; rw [mul_comm b c]; exact_mod_cast h
      · intro h; rw [mul_comm b c] at h; exact_mod_cast h
    · push_cast
      field_simp
    · push_cast
      field_simp
