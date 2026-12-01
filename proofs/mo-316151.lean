import OMAStatements.S_mo_316151
import Mathlib

namespace OMA.S_mo_316151

theorem w_main : ∀ k : ℕ, 0 < k →
    {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard ≤ k := by
  intro k hk
  set m := 2 ^ k - 1 with hm_def
  have h2k : 2 ≤ 2 ^ k := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hm : 0 < m := by omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆ (m.primeFactors : Set ℕ) := by
    intro p ⟨hp, hord⟩
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨hp, ?_, hm.ne'⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hpow : (2 : ZMod p) ^ k = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have hcast : (m : ZMod p) = (2 : ZMod p) ^ k - 1 := by
      rw [hm_def, Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
      simp
    rw [hcast, hpow, sub_self]
  have hcard : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard ≤ m.primeFactors.card := by
    calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
        ≤ (m.primeFactors : Set ℕ).ncard := Set.ncard_le_ncard hsub m.primeFactors.finite_toSet
      _ = m.primeFactors.card := Set.ncard_coe_finset m.primeFactors
  have hpow_le : 2 ^ m.primeFactors.card ≤ 2 ^ k := by
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
      _ ≤ 2 ^ k := Nat.sub_le _ _
  exact hcard.trans ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le)

end OMA.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := OMA.S_mo_316151.w_main
