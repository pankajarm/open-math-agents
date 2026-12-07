import OMAStatements.S_oeis_a128277
import Mathlib

namespace OMA.W210.A128277

open OMA.S_oeis_a128277

theorem len : (1581262341 : ℕ).primeFactorsList.length = 4 := by
  have h3 : Nat.Prime 3 := by norm_num
  have h79 : Nat.Prime 79 := by norm_num
  have h2003 : Nat.Prime 2003 := by norm_num
  have h3331 : Nat.Prime 3331 := by norm_num
  have hp := Nat.primeFactorsList_unique (n := 1581262341) (l := [3, 79, 2003, 3331])
      (by norm_num) (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  rw [← hp.length_eq]
  rfl

set_option maxRecDepth 200000 in
theorem divs (d : ℕ) (hd : d ∣ 2 * 1581262341) : (d + 2 * 1581262341 / d).Prime := by
  have h3 : Nat.Prime 3 := by norm_num
  have h79 : Nat.Prime 79 := by norm_num
  have h2003 : Nat.Prime 2003 := by norm_num
  have h3331 : Nat.Prime 3331 := by norm_num
  have hm : d ∈ Nat.divisors (2 * 3 * 79 * 2003 * 3331) :=
    Nat.mem_divisors.2 ⟨by norm_num at hd ⊢; exact hd, by norm_num⟩
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    Nat.prime_two.divisors, h3.divisors, h79.divisors, h2003.divisors,
    h3331.divisors] at hm
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨a, ha, i, hi, rfl⟩ := hm
  obtain ⟨b, hb, h, hh, rfl⟩ := ha
  obtain ⟨c, hc, g, hg, rfl⟩ := hb
  obtain ⟨e, he, f, hf, rfl⟩ := hc
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;>
    rcases hh with rfl | rfl <;> rcases hi with rfl | rfl <;> norm_num

theorem key : IsTerm 1581262341 := ⟨⟨790631170, by norm_num⟩, len, divs⟩

end OMA.W210.A128277

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128277.main) := by
  intro h
  have hm : (1581262341 : ℕ) ∈ {m : ℕ | OMA.S_oeis_a128277.IsTerm m ∧ m ≤ 2 * 10 ^ 9} :=
    ⟨OMA.W210.A128277.key, by norm_num⟩
  rw [h.1] at hm
  simp at hm
