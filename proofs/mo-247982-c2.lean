import OMAStatements.S_mo_247982_c2
import Mathlib

namespace P1_mo_247982

theorem dvd_iff (p q k : ℕ) : q ∣ p ^ k + 1 ↔ (p : ZMod q) ^ k = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

end P1_mo_247982

theorem OMA.solution : type_of% @OMA.S_mo_247982_c2.main := by
  intro p q hq hq2 hqp
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  set a : ZMod q := (p : ZMod q) with ha_def
  have ha : a ≠ 0 := by
    rw [ha_def, Ne, ZMod.natCast_eq_zero_iff]; exact hqp
  have hn1 : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hfin : IsOfFinOrder a := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨q - 1, by have := hq.two_le; omega, ZMod.pow_card_sub_one_eq_one ha⟩
  have hpos : 0 < orderOf a := hfin.orderOf_pos
  -- from a^k = -1: the order divides 2k but not k
  have key : ∀ k, a ^ k = -1 → orderOf a ∣ 2 * k ∧ ¬ orderOf a ∣ k := by
    intro k hk
    constructor
    · rw [orderOf_dvd_iff_pow_eq_one, pow_mul', hk]; norm_num
    · rw [orderOf_dvd_iff_pow_eq_one, hk]; exact hn1
  refine ⟨?_, ?_, ?_⟩
  · intro hns
    rw [P1_mo_247982.dvd_iff]
    have hq' : (q - 1) / 2 = q / 2 := by
      have hodd : q % 2 = 1 := by
        rcases Nat.even_or_odd q with h | h
        · exfalso; exact hq2 ((hq.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp h)).resolve_left (by norm_num)).symm
        · exact Nat.odd_iff.mp h
      omega
    rw [hq']
    rcases ZMod.pow_div_two_eq_neg_one_or_one q ha with h | h
    · exact absurd ((ZMod.euler_criterion q ha).mpr h) hns
    · exact h
  · rintro ⟨m, hm⟩
    have hm2 : orderOf a / 2 = m := by omega
    rw [hm2]
    have hmpos : 0 < m := by omega
    have ham : a ^ m = -1 := by
      have hsq : (a ^ m) ^ 2 = 1 := by
        rw [← pow_mul, show m * 2 = orderOf a by omega, pow_orderOf_eq_one]
      have hne : a ^ m ≠ 1 := by
        intro h
        have := orderOf_le_of_pow_eq_one hmpos h
        omega
      have hprod : (a ^ m - 1) * (a ^ m + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact eq_neg_of_add_eq_zero_left h
    refine ⟨(P1_mo_247982.dvd_iff p q m).mpr ham, ?_⟩
    intro k hk
    have hk' : a ^ k = -1 := (P1_mo_247982.dvd_iff p q k).mp hk
    obtain ⟨h1, _⟩ := key k hk'
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk'
      exact hn1 hk'.symm
    have hmk : m ∣ k := by
      rw [hm, show m + m = 2 * m by ring] at h1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hmk
  · intro hodd k hk
    obtain ⟨h1, h2⟩ := key k ((P1_mo_247982.dvd_iff p q k).mp hk)
    apply h2
    have hcop : Nat.Coprime (orderOf a) 2 := by
      rw [Nat.coprime_two_right]; exact Nat.not_even_iff_odd.mp hodd
    exact (Nat.Coprime.dvd_mul_left hcop).mp h1
