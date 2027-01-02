import OMAStatements.S_oeis_a019337_c2
import Mathlib

namespace A19337
open OMA.S_oeis_a019337_c2

lemma sq7 : ∀ r < 7, r ≠ 0 → (IsSquare ((r : ℕ) : ZMod 7) ↔ r = 1 ∨ r = 2 ∨ r = 4) := by decide

lemma res (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h7 : p ≠ 7) :
    IsSquare (7 : ZMod p) ↔ p % 28 ∉ classes := by
  have := Fact.mk hp
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hm7 : p % 7 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h
    · omega
    · exact h7 h.symm
  have key : IsSquare ((p : ℕ) : ZMod 7) ↔ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
    have hc : ((p : ℕ) : ZMod 7) = ((p % 7 : ℕ) : ZMod 7) := by simp
    rw [hc]
    exact sq7 _ (Nat.mod_lt _ (by norm_num)) hm7
  have hcl : p % 28 ∉ classes ↔ ((p % 4 = 1 ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)) ∨
      (p % 4 = 3 ∧ ¬ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4))) := by
    simp only [classes, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hcl, show (7 : ZMod p) = ((7 : ℕ) : ZMod p) by norm_num]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h (by norm_num), key]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h (by norm_num) h7, key]
    omega

lemma seven_ne {p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) : (7 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((7 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h')

lemma mem (p : ℕ) (h : IsTerm p) (h2 : p ≠ 2) : p % 28 ∈ classes := by
  obtain ⟨hp, ho⟩ := h
  have := Fact.mk hp
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have h3 := hp.two_le
  have h7 : p ≠ 7 := by
    rintro rfl
    rw [show (7 : ZMod 7) = 0 from rfl, orderOf_zero] at ho
    omega
  by_contra hc
  have hs := (res p hp h2 h7).mpr hc
  rw [ZMod.euler_criterion p (seven_ne hp h7)] at hs
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [ho] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma safe (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (e : p = 2 * q + 1) (hc : p % 28 ∈ classes) :
    IsTerm p := by
  refine ⟨hp, ?_⟩
  have := Fact.mk hp
  have hq2 := hq.two_le
  have h7 : p ≠ 7 := by
    rintro rfl
    simp [classes] at hc
  have hns : ¬ IsSquare (7 : ZMod p) := fun h => (res p hp (by omega) h7).mp h hc
  rw [ZMod.euler_criterion p (seven_ne hp h7), show p / 2 = q by omega] at hns
  have hd : orderOf (7 : ZMod p) ∣ 2 * q := by
    have := ZMod.orderOf_dvd_card_sub_one (seven_ne hp h7)
    rwa [show p - 1 = 2 * q by omega] at this
  have hn : ¬ orderOf (7 : ZMod p) ∣ q := fun h => hns (orderOf_dvd_iff_pow_eq_one.mp h)
  rw [show p - 1 = 2 * q by omega]
  obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl
  · exact absurd (by rw [← hxy, one_mul]; exact hy) hn
  · rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
    · exfalso
      have h1 := pow_orderOf_eq_one (7 : ZMod p)
      rw [← hxy] at h1
      have h48 : ((48 : ℕ) : ZMod p) = 0 := by
        have e48 : ((48 : ℕ) : ZMod p) = (7 : ZMod p) ^ (2 * 1) - 1 := by push_cast; norm_num
        rw [e48, h1, sub_self]
      rw [ZMod.natCast_eq_zero_iff, show 48 = 2 ^ 4 * 3 by norm_num] at h48
      rcases hp.dvd_mul.mp h48 with h | h
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    · exact hxy.symm

lemma t13 : IsTerm 13 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine ⟨by norm_num, orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide) ?_⟩
  intro r hr hd
  have : r ∈ Nat.primeFactors 12 := by simp [hr]; exact hd
  rw [show Nat.primeFactors 12 = {2, 3} by decide +kernel] at this
  simp at this
  rcases this with rfl | rfl <;> decide

lemma t17 : IsTerm 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine ⟨by norm_num, orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide) ?_⟩
  intro r hr hd
  have : r ∈ Nat.primeFactors 16 := by simp [hr]; exact hd
  rw [show Nat.primeFactors 16 = {2} by decide +kernel] at this
  simp at this
  subst this; decide

lemma t71 : IsTerm 71 := by
  have : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  refine ⟨by norm_num, orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide +kernel) ?_⟩
  intro r hr hd
  have : r ∈ Nat.primeFactors 70 := by simp [hr]; exact hd
  rw [show Nat.primeFactors 70 = {2, 5, 7} by decide +kernel] at this
  simp at this
  rcases this with rfl | rfl | rfl <;> decide +kernel

end A19337

theorem OMA.solution : type_of% @OMA.S_oeis_a019337_c2.main := by
  refine ⟨A19337.res, ?_, ?_⟩
  · ext r
    constructor
    · rintro ⟨p, hp, h2, rfl⟩
      exact A19337.mem p hp h2
    · intro hr
      have hr' := hr
      simp only [OMA.S_oeis_a019337_c2.classes, Set.mem_insert_iff, Set.mem_singleton_iff] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨5, A19337.safe 5 2 (by norm_num) (by norm_num) (by norm_num) hr, by norm_num, rfl⟩
      · exact ⟨11, A19337.safe 11 5 (by norm_num) (by norm_num) (by norm_num) hr, by norm_num, rfl⟩
      · exact ⟨13, A19337.t13, by norm_num, rfl⟩
      · exact ⟨71, A19337.t71, by norm_num, rfl⟩
      · exact ⟨17, A19337.t17, by norm_num, rfl⟩
      · exact ⟨23, A19337.safe 23 11 (by norm_num) (by norm_num) (by norm_num) hr, by norm_num, rfl⟩
  · intro p q hp hq e
    exact ⟨fun h => A19337.mem p h (by have := hq.two_le; omega), A19337.safe p q hp hq e⟩
