import OMAStatements.S_mo_40439_c2
import Mathlib

namespace MO40439C2

open OMA.S_mo_40439_c2

theorem fact23 (a j p : ℕ) :
    (2 ^ a * 3 ^ j).factorization p = (if p = 2 then a else 0) + (if p = 3 then j else 0) := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp [Finsupp.single_apply, eq_comm]

theorem rep (n : ℕ) (h : Smooth 3 n) : n = 2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) := by
  apply Nat.eq_of_factorization_eq h.1 (by positivity)
  intro p
  rw [fact23]
  by_cases h2 : p = 2
  · subst h2; simp
  by_cases h3 : p = 3
  · subst h3; simp
  rw [if_neg h2, if_neg h3]
  by_cases hp : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := h.2 p hp hd
    have := hp.two_le
    interval_cases p <;> simp_all
  · exact Nat.factorization_eq_zero_of_not_prime _ hp

theorem smooth23 (a j : ℕ) : Smooth 3 (2 ^ a * 3 ^ j) := by
  refine ⟨by positivity, fun q hq hd => ?_⟩
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h); omega
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h); omega

theorem exp_lt {x y : ℕ} (h : 2 ^ x < 2 ^ y) : x < y :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

end MO40439C2

open OMA.S_mo_40439_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_40439_c2.main := by
  intro b hb j
  classical
  split_ifs with hj
  · set L := Nat.log 2 (3 ^ j)
    have h1 : 2 ^ L ≤ 3 ^ j := Nat.pow_log_le_self 2 (by positivity)
    have h2 : 3 ^ j < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hLb : L < b := MO40439C2.exp_lt (lt_of_le_of_lt h1 hj)
    rw [Finset.card_eq_one]
    refine ⟨2 ^ (b - 1 - L) * 3 ^ j, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · simp only [smoothBits, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨⟨?_, ?_⟩, MO40439C2.smooth23 _ _⟩, ?_⟩
      · calc 2 ^ (b - 1) = 2 ^ (b - 1 - L) * 2 ^ L := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      · calc 2 ^ (b - 1 - L) * 3 ^ j < 2 ^ (b - 1 - L) * 2 ^ (L + 1) :=
            Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = 2 ^ b := by rw [← pow_add]; congr 1; omega
      · rw [MO40439C2.fact23]; simp
    · intro n hn
      simp only [smoothBits, Finset.mem_filter, Finset.mem_Ico] at hn
      obtain ⟨⟨⟨hlo, hhi⟩, hs⟩, hv⟩ := hn
      have hr := MO40439C2.rep n hs
      rw [hv] at hr
      set a := n.factorization 2
      rw [hr] at hlo hhi ⊢
      have e1 : a + L < b := by
        apply MO40439C2.exp_lt
        calc 2 ^ (a + L) = 2 ^ a * 2 ^ L := pow_add _ _ _
          _ ≤ 2 ^ a * 3 ^ j := Nat.mul_le_mul_left _ h1
          _ < 2 ^ b := hhi
      have e2 : b - 1 < a + L + 1 := by
        apply MO40439C2.exp_lt
        calc 2 ^ (b - 1) ≤ 2 ^ a * 3 ^ j := hlo
          _ < 2 ^ a * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
          _ = 2 ^ (a + L + 1) := by rw [← pow_add]; ring_nf
      congr 2
      omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [smoothBits, Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨⟨_, hhi⟩, hs⟩, hv⟩ := hn
    have hr := MO40439C2.rep n hs
    rw [hv] at hr
    apply hj
    calc 3 ^ j ≤ 2 ^ (n.factorization 2) * 3 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
      _ = n := hr.symm
      _ < 2 ^ b := hhi
