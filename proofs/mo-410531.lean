import OMAStatements.S_mo_410531
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_410531 in
theorem OMA.sol_aux_410531_one (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistedDivisor χ n = χ n * ((Nat.divisors n).card : ℂ) := by
  unfold twistedDivisor
  have : ∀ d ∈ Nat.divisors n, χ d * χ (n / d) = χ n := by
    intro d hd
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]

open OMA.S_mo_410531 in
theorem OMA.sol_aux_410531_two (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (N h : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun (n : ℕ) => (n : ZMod q) = a),
          (((Nat.divisors n).card * (Nat.divisors (n + h)).card : ℕ) : ℂ) =
        ((q.totient : ℂ)⁻¹) *
          ∑ χ : DirichletCharacter ℂ q,
            χ a⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              twistedDivisor χ n * ((Nat.divisors (n + h)).card : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  simp_rw [OMA.sol_aux_410531_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro n _
  have key : ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * (χ n * ((Nat.divisors n).card : ℂ) * ((Nat.divisors (n + h)).card : ℂ)) =
      (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n) *
        (((Nat.divisors n).card : ℂ) * ((Nat.divisors (n + h)).card : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro χ _
    ring
  have key2 : ∑ χ : DirichletCharacter ℂ q,
      (q.totient : ℂ)⁻¹ * (χ a⁻¹ * (χ n * ((Nat.divisors n).card : ℂ) *
        ((Nat.divisors (n + h)).card : ℂ))) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * (χ n * ((Nat.divisors n).card : ℂ) * ((Nat.divisors (n + h)).card : ℂ)) := by
    rw [Finset.mul_sum]
  rw [key2, key, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  by_cases hn : (n : ZMod q) = a
  · rw [if_pos hn, if_pos hn.symm]
    push_cast
    field_simp
  · rw [if_neg hn, if_neg (Ne.symm hn)]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_410531.main :=
  ⟨OMA.sol_aux_410531_one, fun q _ a ha N h => OMA.sol_aux_410531_two q a ha N h⟩
