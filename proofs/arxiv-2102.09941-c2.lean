import OMAStatements.S_arxiv_2102_09941_c2
import Mathlib

namespace WE04D

open OMA.S_arxiv_2102_09941_c2

theorem six : divisorSum^[3] 6 = 56 := by decide +kernel

theorem pass1 : ∀ n < 130, 2 ≤ n → n ∣ divisorSum n → n = 6 ∨ n = 28 ∨ n = 120 := by
  decide +kernel

theorem fail3 : ¬ 6 ∣ divisorSum^[3] 6 ∧ ¬ 28 ∣ divisorSum^[3] 28 ∧
    ¬ 120 ∣ divisorSum^[3] 120 := by decide +kernel

theorem of_odd {n : ℕ} (h : OddDiv n) : n ∣ divisorSum n ∧ n ∣ divisorSum^[3] n :=
  ⟨h 1 le_rfl ⟨0, rfl⟩, h 3 (by norm_num) ⟨1, rfl⟩⟩

theorem prime_pow (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) : ¬ p ^ a ∣ divisorSum (p ^ a) := by
  intro h
  have hs : divisorSum (p ^ a) = 1 + p * ∑ i ∈ Finset.range a, p ^ i := by
    rw [divisorSum, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpd : p ∣ divisorSum (p ^ a) := (dvd_pow_self p (by omega)).trans h
  rw [hs] at hpd
  have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp hpd
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem small (n : ℕ) (h2 : 2 ≤ n) (h130 : n < 130) : ¬ OddDiv n := by
  intro h
  obtain ⟨h1, h3⟩ := of_odd h
  rcases pass1 n h130 h2 h1 with rfl | rfl | rfl
  · exact fail3.1 h3
  · exact fail3.2.1 h3
  · exact fail3.2.2 h3

end WE04D

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09941_c2.main := by
  refine ⟨⟨WE04D.six, WE04D.small 6 (by norm_num) (by norm_num)⟩, ?_, WE04D.small⟩
  intro p a hp ha
  exact ⟨WE04D.prime_pow p a hp ha, fun h => WE04D.prime_pow p a hp ha (WE04D.of_odd h).1⟩
