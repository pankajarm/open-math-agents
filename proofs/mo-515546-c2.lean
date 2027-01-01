import OMAStatements.S_mo_515546_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546_c2.main := by
  intro n
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hdvd : ∏ p ∈ S, p ∣ (2 * n).choose n := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.prime
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hp1
      exact hp2.dvd_choose h1 (by omega) h2
  have hle : (n + 1) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod' 
    intro p hp
    have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
    omega
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  calc (n + 1) ^ S.card ≤ ∏ p ∈ S, p := hle
    _ ≤ (2 * n).choose n := Nat.le_of_dvd hpos hdvd
    _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
    _ = 4 ^ n := by rw [pow_mul]; norm_num
