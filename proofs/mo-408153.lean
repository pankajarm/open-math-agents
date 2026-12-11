import OMAStatements.S_mo_408153
import Mathlib

namespace OMA.P408153

theorem two_step (y : ℤ) (hy : Odd y) (j : ℕ) (h : (2:ℤ)^j ∣ y - 1) :
    ∀ k : ℕ, (2:ℤ)^(j+k) ∣ y^(2^k) - 1 := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : y^(2^(k+1)) - 1 = (y^(2^k) - 1) * (y^(2^k) + 1) := by ring
    rw [e, show j + (k+1) = (j+k) + 1 by omega, pow_succ]
    refine mul_dvd_mul ih ?_
    have : Odd (y^(2^k)) := hy.pow
    rw [← even_iff_two_dvd]
    exact this.add_one

theorem lower (p r : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ^ (if p = 2 ∧ 0 < r then r + 2 else r + 1) ∣ a ^ ((p - 1) * p ^ r) - 1 := by
  split_ifs with h
  · obtain ⟨rfl, hr⟩ := h
    have hodd : Odd a := by
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]; exact_mod_cast ha
    have h8 : (2:ℤ)^3 ∣ (a^2) - 1 := by
      have := Int.eight_dvd_sq_sub_one_of_odd hodd; norm_num; exact this
    have := two_step (a^2) hodd.pow 3 h8 (r-1)
    have e1 : (2 - 1) * 2 ^ r = 2 * 2^(r-1) := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r-1, by omega⟩
      simp [pow_succ]; ring
    rw [e1, pow_mul]
    push_cast
    rw [show r + 2 = 3 + (r-1) by omega]
    exact this
  · have hcop : IsCoprime a (p : ℤ) :=
      ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr ha).symm
    have hf := (Int.ModEq.pow_card_sub_one_eq_one hp hcop)
    have h1 : (p : ℤ) ∣ a^(p-1) - 1 := by
      have := (Int.ModEq.dvd hf.symm); exact this
    have := dvd_sub_pow_of_dvd_sub h1 r
    rw [one_pow, ← pow_mul] at this
    exact this

theorem witness (p r : ℕ) (hp : p.Prime) : ∃ a0 : ℕ, ¬ p ∣ a0 ∧ 1 < a0 ∧
    padicValNat p (a0 ^ ((p - 1) * p ^ r) - 1) = (if p = 2 ∧ 0 < r then r + 2 else r + 1) := by
  have := Fact.mk hp
  have hN : (p - 1) * p ^ r ≠ 0 := by
    exact mul_ne_zero (by have := hp.two_le; omega) (pow_ne_zero _ hp.ne_zero)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hev : Even (2 ^ r) := (Nat.even_pow.mpr ⟨even_two, hr.ne'⟩)
      have hN' : 2 ^ r ≠ 0 := by positivity
      have := padicValNat.pow_two_sub_one (x := 3) (by norm_num) (by norm_num) hN' hev
      have h4 : padicValNat 2 (3 + 1) = 2 := by
        rw [show (3:ℕ) + 1 = 2^2 by norm_num, padicValNat.prime_pow]
      have h2 : padicValNat 2 (3 - 1) = 1 := by simp
      have hn : padicValNat 2 (2 ^ r) = r := padicValNat.prime_pow r
      rw [h4, h2, hn] at this
      have e2 : (2 - 1) * 2 ^ r = 2 ^ r := by simp
      rw [e2, if_pos ⟨rfl, hr⟩]; omega
  · have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
    refine ⟨p + 1, ?_, by have := hp.two_le; omega, ?_⟩
    · intro h
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have := padicValNat.pow_sub_pow (p := p) (x := p + 1) (y := 1) hodd (by have := hp.two_le; omega)
      (by simp) (by
        intro h
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)) hN
    rw [one_pow] at this
    rw [this]
    have hpm : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega)
    have h1 : padicValNat p ((p - 1) * p ^ r) = r := by
      rw [padicValNat.mul (by have := hp.two_le; omega) (pow_ne_zero _ hp.ne_zero),
        padicValNat.eq_zero_of_not_dvd hpm, padicValNat.prime_pow]
      simp
    rw [h1]
    simp [hp2, padicValNat_self]
    omega

theorem upper (p r : ℕ) (hp : p.Prime) (d : ℤ)
    (hd : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → d ∣ a ^ ((p - 1) * p ^ r) - 1) :
    d ∣ (p : ℤ) ^ (if p = 2 ∧ 0 < r then r + 2 else r + 1) := by
  have := Fact.mk hp
  set N := (p - 1) * p ^ r with hNdef
  have hN : N ≠ 0 := by
    exact mul_ne_zero (by have := hp.two_le; omega) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨a0, ha0p, ha01, hval⟩ := witness p r hp
  set e := (if p = 2 ∧ 0 < r then r + 2 else r + 1)
  have hcast : (((a0 ^ N - 1 : ℕ)) : ℤ) = (a0 : ℤ) ^ N - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
  have hd0 : d ∣ (a0 : ℤ) ^ N - 1 := hd _ (by exact_mod_cast ha0p)
  have hm : d.natAbs ∣ a0 ^ N - 1 := by
    have : ((d.natAbs : ℕ) : ℤ) ∣ (((a0 ^ N - 1 : ℕ)) : ℤ) := by
      rw [Int.natAbs_dvd, hcast]; exact hd0
    exact_mod_cast this
  have hpos : a0 ^ N - 1 ≠ 0 := by
    have : 1 < a0 ^ N := Nat.one_lt_pow hN ha01
    omega
  have hm0 : d.natAbs ≠ 0 := by
    intro h; rw [h] at hm; exact hpos (Nat.eq_zero_of_zero_dvd hm)
  have huniq : ∀ {q : ℕ}, q.Prime → q ∣ d.natAbs → q = p := by
    intro q hq hqd
    by_contra hne
    have hnp : ¬ (p : ℤ) ∣ (q : ℤ) := by
      intro h
      have : p ∣ q := by exact_mod_cast h
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp this).symm
    have h1 : d ∣ (q : ℤ) ^ N - 1 := hd _ hnp
    have h2 : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqd
    have h3 : (q : ℤ) ∣ (q : ℤ) ^ N := dvd_pow_self _ hN
    have h4 : (q : ℤ) ∣ (q : ℤ) ^ N - ((q : ℤ) ^ N - 1) := dvd_sub h3 (h2.trans h1)
    rw [sub_sub_cancel] at h4
    have : q ∣ 1 := by exact_mod_cast h4
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hm0 huniq
  obtain ⟨k, hpow⟩ : ∃ k, d.natAbs = p ^ k := ⟨_, hpow⟩
  have hk : k ≤ e := by
    rw [← hval]
    rw [← padicValNat_dvd_iff_le hpos]
    rw [← hpow]; exact hm
  have hme : d.natAbs ∣ p ^ e := by
    rw [hpow]; exact pow_dvd_pow p hk
  rw [← Int.natAbs_dvd]
  exact_mod_cast hme

end OMA.P408153

open OMA.P408153 in
theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro p r hp e he
  subst he
  exact ⟨fun a ha => lower p r hp a ha, fun d hd => upper p r hp d hd⟩
