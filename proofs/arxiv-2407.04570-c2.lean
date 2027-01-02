import OMAStatements.S_arxiv_2407_04570_c2
import Mathlib

namespace Q2407Proof

open OMA.S_arxiv_2407_04570_c2

def R (p n : ℕ) : ℕ := Nat.ofDigits p (List.replicate n 1)

theorem ofDigits_rep (p n x : ℕ) : Nat.ofDigits p (List.replicate n x) = x * R p n := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    simp only [R, List.replicate_succ, Nat.ofDigits_cons] at *
    rw [ih]; ring

theorem R_spec (a n : ℕ) : a * R (a + 1) n + 1 = (a + 1) ^ n := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    simp only [R, List.replicate_succ, Nat.ofDigits_cons] at *
    rw [pow_succ, ← ih]; ring

theorem digitSum_rep (p n x : ℕ) (hp : 1 < p) (hn : 0 < n) (hx0 : 0 < x) (hx : x < p) :
    digitSum p (x * R p n) = n * x := by
  rw [← ofDigits_rep, digitSum, Nat.digits_ofDigits p hp]
  · simp
  · intro l hl; rw [List.eq_of_mem_replicate hl]; exact hx
  · intro h
    have := List.getLast_mem h
    rw [List.eq_of_mem_replicate this]; omega

theorem digitSum_pos (p d : ℕ) (hp : 2 ≤ p) (hd : 0 < d) : 0 < digitSum p d := by
  have hne : Nat.digits p d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hd.ne'
  have hl := Nat.getLast_digit_ne_zero p hd.ne'
  have hm := List.getLast_mem hne
  unfold digitSum
  by_contra h0
  have : (Nat.digits p d).sum = 0 := by omega
  rw [List.sum_eq_zero_iff] at this
  exact hl (this _ hm)

theorem arith (c r s m : ℕ) (hc : 2 ≤ c) (hr : 3 ≤ r) (hs : s < r) (hm : r * c + s = m)
    (hne : ¬ (c = 2 ∧ r = 3 ∧ s = 2)) : m < 2 * c * (r - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge c 3 with h | h
  · have hc2 : c = 2 := by omega
    subst hc2
    rcases Nat.lt_or_ge t 3 with h' | h'
    · have : t = 2 := by omega
      subst this
      omega
    · nlinarith
  · nlinarith

end Q2407Proof

open Q2407Proof OMA.S_arxiv_2407_04570_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04570_c2.main := by
  intro p n d hp hn hd hdq h1 h2 h3 hcase
  have hp2 : 2 ≤ p := hp.two_le
  have hp5 : 5 ≤ p := by
    by_contra hlt
    push Not at hlt
    interval_cases p
    · exact h1 (by simp [Nat.mod_one])
    · omega
    · norm_num at hp
  have hodd : p % 2 = 1 := by
    have := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp this
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hRs := R_spec a n
  have hpow : a + 1 ≤ (a + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hRpos : 0 < R (a + 1) n := by
    by_contra h0; simp at h0; rw [h0] at hRs; omega
  have hQ : (a + 1) ^ n - 1 = a * R (a + 1) n := by omega
  set r := digitSum (a + 1) d with hr
  have hmod : d ≡ r [MOD a] := Nat.modEq_digits_sum a (a + 1) (by
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]) d
  have hle : r ≤ d := Nat.digit_sum_le _ _
  have hrpos : 0 < r := digitSum_pos _ _ (by omega) hd
  have hdm : d % a = r % a := hmod
  rcases hcase with hA | hB
  · -- small digit sum
    have hr1 : r ≠ 1 := by
      intro h; apply h1; rw [hdm, h]
    have hrh : r ≠ (a + 1 + 1) / 2 := by
      intro h; apply h2; rw [hdm, h]
    have hr3 : 3 ≤ r := by omega
    set c := a / r with hcdef
    have hdiv := Nat.div_add_mod a r
    have hsr : a % r < r := Nat.mod_lt _ hrpos
    have hc1 : 1 ≤ c := Nat.div_pos hA hrpos
    have hcr : c * r ≤ a := by
      have := Nat.div_mul_le_self a r; simpa [hcdef] using this
    have key : a < 2 * c * (r - 1) := by
      rcases Nat.lt_or_ge ((a + 1 + 1) / 2) r with hbig | hsmall
      · have hc2 : c < 2 := by
          by_contra hh; push Not at hh
          have : 2 * r ≤ c * r := Nat.mul_le_mul_right _ hh
          omega
        have : c = 1 := by omega
        rw [this]; omega
      · have hc2 : 2 ≤ c := (Nat.le_div_iff_mul_le hrpos).mpr (by omega)
        apply arith c r (a % r) a hc2 hr3 hsr (by rw [← hcdef] at hdiv; linarith)
        rintro ⟨hc2', hr3', hs⟩
        have ha : a = 8 := by
          rw [← hcdef, hc2', hr3'] at hdiv
          rw [hr3'] at hs
          omega
        subst ha
        norm_num at hp
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hdk : d = r + a * k := by omega
    refine ⟨c * R (a + 1) n, Nat.mul_pos (by omega) hRpos, ?_, ?_⟩
    · rw [hQ]; exact Nat.mul_le_mul_right _ (by nlinarith)
    · have hstar : OMA.S_arxiv_2407_04570_c2.star ((a + 1) ^ n) (c * R (a + 1) n) d = (c * r) * R (a + 1) n := by
        unfold OMA.S_arxiv_2407_04570_c2.star
        rw [if_neg (by
          rintro (h | h)
          · exact absurd h (Nat.mul_pos (by omega) hRpos).ne'
          · omega), hQ]
        have hcrR : 1 ≤ c * r * R (a + 1) n := Nat.mul_pos (Nat.mul_pos (by omega) hrpos) hRpos
        have he : c * R (a + 1) n * d - 1 = (c * r * R (a + 1) n - 1) + (c * k) * (a * R (a + 1) n) := by
          rw [hdk]
          have : c * R (a + 1) n * (r + a * k) = c * r * R (a + 1) n + (c * k) * (a * R (a + 1) n) := by ring
          rw [this]; omega
        rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        · omega
        · have : c * r * R (a + 1) n ≤ a * R (a + 1) n := Nat.mul_le_mul_right _ hcr
          omega
      rw [hstar, digitSum_rep _ _ _ (by omega) hn (Nat.mul_pos (by omega) hrpos) (Nat.lt_succ_of_le hcr),
        digitSum_rep _ _ _ (by omega) hn (by omega) (lt_of_le_of_lt (Nat.div_le_self a r) (Nat.lt_succ_self a))]
      have : a + 2 * c < 2 * (c * r) := by
        have : 2 * c * (r - 1) + 2 * c = 2 * (c * r) := by
          obtain ⟨t, ht⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
          rw [ht]; simp; ring
        omega
      nlinarith
  · -- e = 1
    refine ⟨1, by omega, by omega, ?_⟩
    have hstar : OMA.S_arxiv_2407_04570_c2.star ((a + 1) ^ n) 1 d = d := by
      unfold OMA.S_arxiv_2407_04570_c2.star
      rw [if_neg (by omega), one_mul, Nat.mod_eq_of_lt (by omega)]
      omega
    have h1s : digitSum (a + 1) 1 = 1 := by
      simp [digitSum, Nat.digits_of_lt (a + 1) 1 (by omega) (by omega)]
    rw [hstar, h1s]
    omega
