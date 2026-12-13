import OMAStatements.S_mo_70319
import Mathlib
-- Credit: @pankajarm

theorem x216_rsa_aux {n : ℕ} [NeZero n] (m : (ZMod n)ˣ) (e d : ℕ)
    (h : e * d ≡ 1 [MOD Nat.totient n]) : (m ^ e) ^ d = m := by
  have ht : m ^ Nat.totient n = 1 := ZMod.pow_totient m
  rw [← pow_mul, pow_eq_pow_mod _ ht, h, ← pow_eq_pow_mod _ ht, pow_one]

theorem x216_totient77 : Nat.totient 77 = 60 := by
  rw [show (77:ℕ) = 7 * 11 by norm_num, Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

theorem x216_two_unit : IsUnit (2 : ZMod 77) := by
  rw [show (2 : ZMod 77) = ((2:ℕ) : ZMod 77) by norm_num]
  exact (ZMod.unitOfCoprime 2 (by norm_num)).isUnit

theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ m₁ m₂ c
    exact ⟨m₁ - c, m₂ - c, by abel, by abel⟩
  · intro n _ c m₁ m₂ e₁ d₁ e₂ d₂ h1 h2 hc1 hc2
    subst hc1
    exact ⟨x216_rsa_aux m₁ e₁ d₁ h1, by rw [← hc2]; exact x216_rsa_aux m₂ e₂ d₂ h2⟩
  · set u := x216_two_unit.unit with hu
    refine ⟨u, u, u ^ 7, 1, 1, 43, 7, ?_, ?_, ?_, pow_one u, ?_, pow_one u, rfl⟩
    · intro h
      have := congrArg (fun x : (ZMod 77)ˣ => (x : ZMod 77)) h
      simp only [Units.val_pow_eq_pow_val, hu, IsUnit.unit_spec] at this
      revert this; decide
    · norm_num [Nat.ModEq, x216_totient77]
    · norm_num [Nat.ModEq, x216_totient77]
    · exact x216_rsa_aux u 7 43 (by norm_num [Nat.ModEq, x216_totient77])
