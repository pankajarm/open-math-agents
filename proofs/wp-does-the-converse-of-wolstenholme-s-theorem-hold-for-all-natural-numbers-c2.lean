import OMAStatements.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2
import Mathlib

namespace V3wolst
open OMA.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem lucasA (t : ℕ) (ht : 0 < t) :
    Nat.choose (4 * t - 1) (2 * t - 1) % 2 = Nat.choose (2 * t - 1) (t - 1) % 2 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4 * t - 1) (k := 2 * t - 1) (p := 2)
  have e1 : (4 * t - 1) % 2 = 1 := by omega
  have e2 : (2 * t - 1) % 2 = 1 := by omega
  have e3 : (4 * t - 1) / 2 = 2 * t - 1 := by omega
  have e4 : (2 * t - 1) / 2 = t - 1 := by omega
  rw [e1, e2, e3, e4] at h
  simpa [Nat.ModEq] using h

theorem lucasB (w : ℕ) (hw : 0 < w) : 2 ∣ Nat.choose (4 * w + 1) (2 * w) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 4 * w + 1) (k := 2 * w) (p := 2)
  have e1 : (4 * w + 1) % 2 = 1 := by omega
  have e2 : (2 * w) % 2 = 0 := by omega
  have e3 : (4 * w + 1) / 2 = 2 * w := by omega
  have e4 : (2 * w) / 2 = w := by omega
  rw [e1, e2, e3, e4] at h
  have hc : 2 ∣ Nat.choose (2 * w) w := by
    have := Nat.two_dvd_centralBinom_of_one_le hw
    rwa [Nat.centralBinom_eq_two_mul_choose] at this
  simp only [Nat.choose_zero_right, one_mul] at h
  exact (Nat.modEq_zero_iff_dvd.1 (h.trans (Nat.modEq_zero_iff_dvd.2 hc)))

theorem even_choose (n : ℕ) : 0 < n → (∀ k : ℕ, n ≠ 2 ^ k) → 2 ∣ Nat.choose (2 * n - 1) (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hk
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨w, rfl⟩
    · have ht : 0 < t := by omega
      have hk' : ∀ k : ℕ, t ≠ 2 ^ k := by
        intro k hkt; apply hk (k + 1); rw [pow_succ, ← hkt]; ring
      have := ih t (by omega) ht hk'
      have hA := lucasA t ht
      have e5 : 2 * (t + t) - 1 = 4 * t - 1 := by omega
      have e6 : t + t - 1 = 2 * t - 1 := by omega
      rw [e5, e6]
      omega
    · have hw : 0 < w := by
        rcases Nat.eq_zero_or_pos w with h | h
        · exact absurd (by simp [h]) (hk 0)
        · exact h
      have e5 : 2 * (2 * w + 1) - 1 = 4 * w + 1 := by omega
      have e6 : 2 * w + 1 - 1 = 2 * w := by omega
      rw [e5, e6]
      exact lucasB w hw

end V3wolst

theorem OMA.solution : type_of% @OMA.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2.main := by
  refine ⟨V3wolst.even_choose, ?_⟩
  intro n hev hn hk hW
  have h2 := V3wolst.even_choose n hn hk
  have hd : 2 ∣ n ^ 3 := dvd_pow (even_iff_two_dvd.1 hev) (by norm_num)
  have hm : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD 2] := Nat.ModEq.of_dvd hd hW
  unfold Nat.ModEq at hm
  omega
