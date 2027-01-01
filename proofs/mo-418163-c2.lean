import OMAStatements.S_mo_418163_c2
import Mathlib

namespace W2M418163

lemma reach (k : ℕ) (hk : 2 ≤ k) (h : ℕ) (hh : h < 2 ^ (k - 2)) :
    ∃ n : ℕ, n < 2 ^ (2 * k) ∧ OMA.S_mo_418163_c2.H k n = h := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hh
  set K := 2 ^ (j + 2) with hK
  have hKj : K = 4 * 2 ^ j := by rw [hK, pow_add]; ring
  have hpos : 0 < 2 ^ j := by positivity
  set M := (h + 1) * K - 1 with hM
  set n := Nat.sqrt M with hn
  have h1 : n * n ≤ M := Nat.sqrt_le M
  have h2 : M < (n + 1) * (n + 1) := Nat.lt_succ_sqrt M
  -- `n < 2^(j+1)`, since `n² ≤ M < 2^(2j+2)`
  have hMb : M < 2 ^ (j + 1) * 2 ^ (j + 1) := by
    have : (h + 1) * K ≤ 2 ^ j * K := Nat.mul_le_mul_right _ hh
    have e : 2 ^ (j + 1) * 2 ^ (j + 1) = 2 ^ j * K := by rw [hKj, pow_succ]; ring
    have : 1 ≤ (h + 1) * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hn1 : n < 2 ^ (j + 1) := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul hc hc
    omega
  have hlo : h * K ≤ n ^ 2 := by
    have : 2 * n + 1 ≤ K := by rw [hKj, pow_succ] at *; omega
    have e1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    have e2 : (h + 1) * K = h * K + K := by ring
    have : 1 ≤ (h + 1) * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [pow_two]; omega
  have hhi : n ^ 2 < (h + 1) * K := by
    have : 1 ≤ (h + 1) * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [pow_two]; omega
  have hdiv : n ^ 2 / K = h := by
    have hKp : 0 < K := by positivity
    have a : h ≤ n ^ 2 / K := (Nat.le_div_iff_mul_le hKp).2 hlo
    have b : n ^ 2 / K < h + 1 := (Nat.div_lt_iff_lt_mul hKp).2 hhi
    omega
  refine ⟨n, ?_, ?_⟩
  · calc n < 2 ^ (j + 1) := hn1
      _ ≤ 2 ^ (2 * (j + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · unfold OMA.S_mo_418163_c2.H
    rw [← hK, hdiv]
    apply Nat.mod_eq_of_lt
    calc h < 2 ^ j := hh
      _ ≤ 2 ^ (2 * (j + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end W2M418163

theorem OMA.solution : type_of% @OMA.S_mo_418163_c2.main := by
  refine ⟨W2M418163.reach, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_418163_c2.H; decide +kernel
  · unfold OMA.S_mo_418163_c2.H; decide +kernel
  · unfold OMA.S_mo_418163_c2.H; decide +kernel
