import OMAStatements.S_oeis_a356886_c2
import Mathlib

namespace OMA.A356886c2Proof

open OMA.S_oeis_a356886_c2

/-! The lemmas gap to at_pow are copied from proofs/oeis-a356886.lean (by xor2k, pull request 65996). -/

private def gap (n : ℕ) := 2 ^ Nat.clog 2 n - n

private theorem first : a 1 = 1 := by simp [a, terms]

private theorem step (j : ℕ) : a (j + 2) = next (j + 2) (terms j) := by
  simp [a, terms, show j + 2 - 1 = j + 1 by omega]

private theorem length_terms (j : ℕ) : (terms j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

private theorem mem_terms (j x : ℕ) :
    x ∈ terms j ↔ ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ a i = x := by
  induction j with
  | zero =>
    simp only [terms, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, by omega, by omega, first⟩
    · rintro ⟨i, hi, hj, he⟩
      have : i = 1 := by omega
      subst i
      exact he.symm.trans first
  | succ j ih =>
    rw [terms, List.mem_cons, ih, ← step]
    constructor
    · rintro (rfl | ⟨i, hi, hj, rfl⟩)
      · exact ⟨j + 2, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hj, rfl⟩
      by_cases h : i = j + 2
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨i, hi, by omega, rfl⟩

private theorem get_terms (j r : ℕ) (hr : r ≤ j) :
    (terms j).reverse.getD r 0 = a (r + 1) := by
  induction j with
  | zero =>
    have : r = 0 := by omega
    subst r
    simp [terms, first]
  | succ j ih =>
    rw [terms, List.reverse_cons]
    by_cases h : r ≤ j
    · rw [List.getD_append _ _ _ _ (by simpa [length_terms] using Nat.lt_succ_of_le h)]
      exact ih h
    · have : r = j + 1 := by omega
      subst r
      rw [List.getD_append_right _ _ _ _ (by simp [length_terms])]
      simp [length_terms, step]

private theorem gap_lt {n : ℕ} (hn : 1 < n) : gap n < n := by
  have h : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have he : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
  have he' : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
    conv_lhs => rw [← he, pow_succ]
  unfold gap
  omega

private theorem at_gap_zero (j : ℕ) (h : gap (j + 2) = 0) :
    a (j + 2) = j + 2 := by
  rw [step, next, if_pos (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) = 0 from h)]

private theorem at_gap_pos (j : ℕ) (h : gap (j + 2) ≠ 0) :
    a (j + 2) =
      sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
        v = p * a (gap (j + 2))} := by
  have hg := gap_lt (n := j + 2) (by omega)
  have he : gap (j + 2) - 1 + 1 = gap (j + 2) := by omega
  rw [step, next, if_neg (show 2 ^ Nat.clog 2 (j + 2) - (j + 2) ≠ 0 from h)]
  change sInf {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    v = p * (terms j).reverse.getD (gap (j + 2) - 1) 0} = _
  rw [get_terms _ _ (by omega), he]

private theorem candidate_exists (j x : ℕ) (hx : 0 < x) :
    Set.Nonempty {v : ℕ | v ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ v = p * x} := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes ((terms j).sum + 3)
  refine ⟨p * x, ?_, p, hp', by omega, rfl⟩
  intro hm
  have hs := List.le_sum_of_mem hm
  have hl : p ≤ p * x := by simpa using Nat.mul_le_mul_left p (show 1 ≤ x by omega)
  omega

private theorem positive (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | ⟨j, rfl⟩ : n = 1 ∨ ∃ j, n = j + 2 := by
      by_cases h : n = 1
      · exact Or.inl h
      · exact Or.inr ⟨n - 2, by omega⟩
    · simp [first]
    by_cases h : gap (j + 2) = 0
    · rw [at_gap_zero j h]
      omega
    · have hp := ih _ (gap_lt (by omega)) (by omega : 1 ≤ gap (j + 2))
      rw [at_gap_pos j h]
      obtain ⟨_, p, pp, _, he⟩ := Nat.sInf_mem (candidate_exists j _ hp)
      rw [he]
      exact Nat.mul_pos pp.pos hp

private theorem chosen (j : ℕ) (h : gap (j + 2) ≠ 0) :
    a (j + 2) ∉ terms j ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      a (j + 2) = p * a (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_mem (candidate_exists j _ (positive _ (by omega)))

private theorem chosen_le (j : ℕ) (h : gap (j + 2) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : p * a (gap (j + 2)) ∉ terms j) :
    a (j + 2) ≤ p * a (gap (j + 2)) := by
  rw [at_gap_pos j h]
  exact Nat.sInf_le ⟨hm, p, hp, hp2, rfl⟩

private theorem no_odd_prime_dvd_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ 2 ^ m := by
  intro hd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))

private theorem fresh (j : ℕ) : a (j + 2) ∉ terms j := by
  by_cases h : gap (j + 2) = 0
  · intro hm
    obtain ⟨i, hi, hj, he⟩ := (mem_terms j _).mp hm
    rw [at_gap_zero j h] at he
    have hpw : 2 ^ Nat.clog 2 (j + 2) = j + 2 := by
      have := Nat.le_pow_clog (by decide : 1 < 2) (j + 2)
      unfold gap at h
      omega
    obtain rfl | ⟨k, rfl⟩ : i = 1 ∨ ∃ k, i = k + 2 := by
      by_cases h1 : i = 1
      · exact Or.inl h1
      · exact Or.inr ⟨i - 2, by omega⟩
    · rw [first] at he
      omega
    · by_cases hk : gap (k + 2) = 0
      · rw [at_gap_zero k hk] at he
        omega
      · obtain ⟨_, p, pp, p2, he'⟩ := chosen k hk
        exact no_odd_prime_dvd_pow pp p2 ⟨_, by rw [hpw, ← he, he']⟩
  · exact (chosen j h).1

private theorem distinct_of_lt {i n : ℕ} (hi : 1 ≤ i) (hin : i < n) : a i ≠ a n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  intro h
  exact fresh j ((mem_terms j _).mpr ⟨i, hi, by omega, h⟩)

private theorem at_pow (m : ℕ) : a (2 ^ m) = 2 ^ m := by
  cases m with
  | zero => simpa using first
  | succ m =>
    have h : 2 ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := m)
      omega
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ (m + 1) = j + 2 := ⟨2 ^ (m + 1) - 2, by omega⟩
    rw [hj]
    apply at_gap_zero
    rw [← hj]
    simp [gap, Nat.clog_pow _ _ (by decide : 1 < 2)]

/-- Each positive gap occurs at arbitrarily large indices. -/

private theorem clog_two_mul {n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 (2 * n) = Nat.clog 2 n + 1 := by
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    omega
  · by_contra hc
    push Not at hc
    have h2 : 2 * n ≤ 2 ^ Nat.clog 2 n :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega)
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · have h3 : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn1
      have hp := Nat.clog_pos (by decide : 1 < 2) hn1
      have he : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
        rw [← pow_succ]
        congr 1 <;> omega
      omega
    · have : n = 1 := by omega
      subst this
      simp at h2

private theorem gap_two_mul {n : ℕ} (hn : 1 ≤ n) : gap (2 * n) = 2 * gap n := by
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
  unfold gap
  rw [clog_two_mul hn, pow_succ]
  omega

private theorem eq_pow_of_gap_zero {n : ℕ} (h : gap n = 0) : n = 2 ^ Nat.clog 2 n := by
  have h1 := Nat.le_pow_clog (by decide : 1 < 2) n
  unfold gap at h
  omega

private theorem odd_val (n : ℕ) (hn : 1 ≤ n) (ho : Odd n) : Odd (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have hc := Nat.clog_pos (by decide : 1 < 2) hn1
      have he : 2 ^ Nat.clog 2 (j + 2) = 2 * 2 ^ (Nat.clog 2 (j + 2) - 1) := by
        rw [← pow_succ']
        congr 1 <;> omega
      have h1 := Nat.le_pow_clog (by decide : 1 < 2) (j + 2)
      obtain ⟨t, ht⟩ := ho
      have hg : gap (j + 2) ≠ 0 := by
        unfold gap
        omega
      have hgo : Odd (gap (j + 2)) := by
        refine ⟨2 ^ (Nat.clog 2 (j + 2) - 1) - t - 1, ?_⟩
        unfold gap
        omega
      obtain ⟨_, p, pp, p2, hpe⟩ := chosen j hg
      rw [hpe]
      exact (pp.eq_two_or_odd'.resolve_left p2).mul
        (ih _ (gap_lt hn1) (by omega) hgo)
    · have : n = 1 := by omega
      subst this
      rw [first]
      decide

private theorem double (n : ℕ) (hn : 1 ≤ n) : a (2 * n) = 2 * a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hg : gap n = 0
    · have hpow := eq_pow_of_gap_zero hg
      rw [hpow, ← pow_succ', at_pow, at_pow, pow_succ']
    · have hn2 : 2 ≤ n := by
        by_contra h
        have : n = 1 := by omega
        subst this
        exact hg (by decide)
      have hk := gap_lt (show 1 < n by omega)
      have hk1 : 1 ≤ gap n := Nat.one_le_iff_ne_zero.mpr hg
      have ihk := ih _ hk hk1
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have hG : gap (2 * (j + 2)) = 2 * gap (j + 2) := gap_two_mul hn
      have hJ : 2 * (j + 2) = (2 * j + 2) + 2 := by ring
      have hG' : gap ((2 * j + 2) + 2) ≠ 0 := by rw [← hJ, hG]; omega
      have hGe : gap ((2 * j + 2) + 2) = 2 * gap (j + 2) := by rw [← hJ, hG]
      obtain ⟨hA1, p, pp, p2, hA2⟩ := chosen (2 * j + 2) hG'
      obtain ⟨hB1, q, qp, q2, hB2⟩ := chosen j hg
      rw [hGe, ihk] at hA2
      rw [hJ]
      apply le_antisymm
      · -- 2 a(n) is a candidate at index 2n
        have hc : q * a (gap ((2 * j + 2) + 2)) ∉ terms (2 * j + 2) := by
          rw [hGe, ihk]
          intro hm
          obtain ⟨i, hi1, hi2, hie⟩ := (mem_terms _ _).mp hm
          have hev : ¬ Odd i := by
            intro hio
            have := odd_val i hi1 hio
            rw [hie] at this
            obtain ⟨s, hs⟩ := this
            have : q * (2 * a (gap (j + 2))) = 2 * (q * a (gap (j + 2))) := by ring
            omega
          obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t := by
            rcases Nat.even_or_odd i with ⟨t, ht⟩ | h
            · exact ⟨t, by omega⟩
            · exact absurd h hev
          have ht1 : 1 ≤ t := by omega
          have htn : t < j + 2 := by omega
          rw [ih t htn ht1] at hie
          have : a t = a (j + 2) := by
            rw [hB2]
            have : q * (2 * a (gap (j + 2))) = 2 * (q * a (gap (j + 2))) := by ring
            omega
          exact distinct_of_lt ht1 htn this
        have := chosen_le (2 * j + 2) hG' qp q2 hc
        rw [hGe, ihk] at this
        rw [hB2]
        calc a (2 * j + 2 + 2) ≤ q * (2 * a (gap (j + 2))) := this
          _ = 2 * (q * a (gap (j + 2))) := by ring
      · -- a(2n) / 2 is a candidate at index n
        have hc : p * a (gap (j + 2)) ∉ terms j := by
          intro hm
          obtain ⟨i, hi1, hi2, hie⟩ := (mem_terms _ _).mp hm
          have hin : i < j + 2 := by omega
          have h2i : a (2 * i) = a (2 * j + 2 + 2) := by
            rw [ih i hin hi1, hie, hA2]
            ring
          exact distinct_of_lt (by omega) (by omega) h2i
        have := chosen_le j hg pp p2 hc
        rw [hA2]
        calc 2 * a (j + 2) ≤ 2 * (p * a (gap (j + 2))) := by omega
          _ = p * (2 * a (gap (j + 2))) := by ring

private theorem one_only {i : ℕ} (hi : 1 ≤ i) (h : a i = 1) : i = 1 := by
  by_contra hne
  exact distinct_of_lt (le_refl 1) (show 1 < i by omega) (by rw [first, h])

private theorem prime_idx {i : ℕ} (hi : 1 ≤ i) (hp : (a i).Prime) (h2 : a i ≠ 2) :
    ∃ m, 2 ≤ m ∧ i = 2 ^ m - 1 := by
  rcases Nat.lt_or_ge 1 i with hi1 | hi1
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have hc := Nat.clog_pos (by decide : 1 < 2) hi1
    by_cases hg : gap (j + 2) = 0
    · exfalso
      have hpow := eq_pow_of_gap_zero hg
      rw [at_gap_zero j hg] at hp h2
      have hd : 2 ∣ j + 2 := by
        rw [hpow]
        exact dvd_pow_self 2 (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
      · omega
      · exact h2 h.symm
    · obtain ⟨_, p, pp, _, hpe⟩ := chosen j hg
      rw [hpe] at hp
      have h1 : a (gap (j + 2)) = 1 := by
        rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h pp.one_lt.ne'
      have hg1 := one_only (Nat.one_le_iff_ne_zero.mpr hg) h1
      refine ⟨Nat.clog 2 (j + 2), ?_, ?_⟩
      · by_contra hlt
        have : Nat.clog 2 (j + 2) = 1 := by omega
        unfold gap at hg1
        rw [this] at hg1
        omega
      · unfold gap at hg1
        omega
  · have : i = 1 := by omega
    subst this
    rw [first] at hp
    exact absurd hp Nat.not_prime_one

private theorem gap_mersenne {m : ℕ} (hm : 2 ≤ m) : gap (2 ^ m - 1) = 1 := by
  have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1 <;> omega
  have hp1 : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : Nat.clog 2 (2 ^ m - 1) = m := by
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    · by_contra hlt
      push Not at hlt
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
        (show Nat.clog 2 (2 ^ m - 1) ≤ m - 1 by omega)
      omega
  unfold gap
  rw [hc]
  omega

private theorem mersenne (m : ℕ) (hm : 2 ≤ m) : a (2 ^ m - 1) = Nat.nth Nat.Prime (m - 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']
      congr 1 <;> omega
    have hp1 : 2 ≤ 2 ^ (m - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ m - 1 = j + 2 := ⟨2 ^ m - 3, by omega⟩
    have hg1 : gap (j + 2) = 1 := by rw [← hj]; exact gap_mersenne hm
    have hg : gap (j + 2) ≠ 0 := by omega
    have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
    have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
    have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective hinf
    -- every odd prime among a(1), ..., a(2^m - 2) is nth Prime r with 1 ≤ r ≤ m - 2
    have hin : ∀ x ∈ terms j, x.Prime → x ≠ 2 → ∃ r, 1 ≤ r ∧ r + 2 ≤ m ∧ x = Nat.nth Nat.Prime r := by
      intro x hx hxp hx2
      obtain ⟨i, hi1, hi2, rfl⟩ := (mem_terms _ _).mp hx
      obtain ⟨t, ht2, rfl⟩ := prime_idx hi1 hxp hx2
      have htm : t < m := by
        by_contra hle
        have : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact ⟨t - 1, by omega, by omega, ih t htm ht2⟩
    have hP2 : Nat.nth Nat.Prime (m - 1) ≠ 2 := by
      intro h
      have := hmono (show 0 < m - 1 by omega)
      rw [h, Nat.nth_prime_zero_eq_two] at this
      exact lt_irrefl _ this
    have hPp := Nat.prime_nth_prime (m - 1)
    rw [hj]
    apply le_antisymm
    · have hc : Nat.nth Nat.Prime (m - 1) * a (gap (j + 2)) ∉ terms j := by
        rw [hg1, first, mul_one]
        intro hm'
        obtain ⟨r, _, hr2, hr⟩ := hin _ hm' hPp hP2
        have := hinj hr
        omega
      have := chosen_le j hg hPp hP2 hc
      rwa [hg1, first, mul_one] at this
    · obtain ⟨hA1, p, pp, p2, hpe⟩ := chosen j hg
      rw [hg1, first, mul_one] at hpe
      rw [hpe]
      have hr : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count pp
      obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.count Nat.Prime p := ⟨_, rfl⟩
      rw [← hrdef] at hr
      by_contra hlt
      push Not at hlt
      have hrm : r < m - 1 := by
        by_contra hge
        have := hmono.monotone (show m - 1 ≤ r by omega)
        rw [hr] at this
        omega
      have hr1 : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        rw [this, Nat.nth_prime_zero_eq_two] at hr
        exact p2 hr.symm
      apply hA1
      rw [hpe]
      apply (mem_terms _ _).mpr
      refine ⟨2 ^ (r + 1) - 1, ?_, ?_, ?_⟩
      · have : 2 ≤ 2 ^ (r + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 ^ (r + 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [ih (r + 1) (by omega) (by omega)]
        simpa using hr

end OMA.A356886c2Proof

open OMA.S_oeis_a356886_c2 OMA.A356886c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a356886_c2.main :=
  ⟨double, mersenne⟩
