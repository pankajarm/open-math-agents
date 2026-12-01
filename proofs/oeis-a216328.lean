import OMAStatements.S_oeis_a216328
import Mathlib

open UniqueFactorizationMonoid in
theorem OMA.a216328_mem (k : ℕ) : 243 ^ (84 * k + 1) ∈ OMA.S_oeis_a216328.abcValues := by
  set b := 243 ^ (84 * k + 1) with hb
  have h49 : 49 ∣ b + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hb, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  obtain ⟨c, hc⟩ := h49
  have hbpos : 0 < b := by positivity
  refine ⟨hbpos, ?_, ?_⟩
  · exact Nat.Coprime.pow_right _ (by norm_num)
  · have d1 : radical (2 * b * (b + 2)) ∣ radical 2 * radical b * radical (b + 2) :=
      radical_mul_dvd.trans (mul_dvd_mul_right radical_mul_dvd _)
    have d2 : radical (2:ℕ) ∣ 2 := radical_dvd_self
    have d3 : radical b ∣ 3 := by
      rw [hb, show (243:ℕ) = 3 ^ 5 by norm_num, ← pow_mul]
      exact radical_pow_dvd.trans radical_dvd_self
    have d4 : radical (b + 2) ∣ 7 * c := by
      rw [hc, show (49:ℕ) = 7 ^ 2 by norm_num]
      exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        radical_dvd_self)
    have d5 : radical (2 * b * (b + 2)) ∣ 2 * 3 * (7 * c) :=
      d1.trans (mul_dvd_mul (mul_dvd_mul d2 d3) d4)
    have cpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have := Nat.le_of_dvd (by positivity) d5
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a216328.main := by
  refine ⟨OMA.a216328_mem, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 243 ^ (84 * k + 1)) ?_
    OMA.a216328_mem
  intro x y hxy
  have := Nat.pow_right_injective (le_of_lt (by norm_num : 2 < 243)) hxy
  omega

