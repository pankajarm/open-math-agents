import OMAStatements.S_arxiv_2607_06773_c2
import Mathlib

namespace Ke2SparseCantor

open OMA.S_arxiv_2607_06773_c2

lemma term_nonneg {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) (k : ℕ) : 0 ≤ b k / 2 ^ k := by
  rcases hb01 k with h | h <;> rw [h] <;> positivity

lemma term_le {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) (k : ℕ) :
    b k / 2 ^ k ≤ ((1 : ℝ) / 2) ^ k := by
  rw [div_pow, one_pow]
  rcases hb01 k with h | h
  · rw [h, zero_div]
    positivity
  · rw [h]

lemma term_summable {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) :
    Summable (fun k => b k / 2 ^ k) :=
  Summable.of_nonneg_of_le (term_nonneg hb01) (term_le hb01) summable_geometric_two

lemma tail_nonneg {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) (K : ℕ) :
    0 ≤ ∑' i, b (i + K) / 2 ^ (i + K) :=
  tsum_nonneg fun i => term_nonneg hb01 (i + K)

lemma tail_le {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) (K : ℕ) :
    ∑' i, b (i + K) / 2 ^ (i + K) ≤ 2 * ((1 : ℝ) / 2) ^ K := by
  have hs1 : Summable (fun i => b (i + K) / 2 ^ (i + K)) :=
    (summable_nat_add_iff K).mpr (term_summable hb01)
  have hs2 : Summable (fun i : ℕ => ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ K) :=
    summable_geometric_two.mul_right _
  calc ∑' i, b (i + K) / 2 ^ (i + K)
      ≤ ∑' i : ℕ, ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2) ^ K := by
        refine hs1.tsum_le_tsum (fun i => ?_) hs2
        rw [← pow_add]
        exact term_le hb01 (i + K)
    _ = 2 * ((1 : ℝ) / 2) ^ K := by
        rw [tsum_mul_right, tsum_geometric_two]

lemma split {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1) (K : ℕ) :
    ∑' k, b k / 2 ^ k =
      ∑ k ∈ Finset.range K, b k / 2 ^ k + ∑' i, b (i + K) / 2 ^ (i + K) :=
  ((term_summable hb01).sum_add_tsum_nat_add K).symm

/-- Before the gap, the partial sum times any multiple of `2^t` is an integer. -/
lemma head_int {S : Set ℕ} {b : ℕ → ℝ} (hb01 : ∀ k, b k = 0 ∨ b k = 1)
    (hbS : ∀ k, k ∉ S → b k = 0) {L t : ℕ} (hgap : ∀ k ∈ S, ¬ (t + 1 ≤ k ∧ k ≤ L * t))
    (m : ℕ) (hm : 2 ^ t ∣ m) :
    ∃ M : ℤ, (∑ k ∈ Finset.range (L * t + 1), b k / 2 ^ k) * (m : ℝ) = (M : ℝ) := by
  rw [Finset.sum_mul]
  refine Finset.sum_induction _ (fun y : ℝ => ∃ M : ℤ, y = (M : ℝ)) ?_ ?_ ?_
  · rintro a c ⟨A, rfl⟩ ⟨C, rfl⟩
    exact ⟨A + C, by push_cast; ring⟩
  · exact ⟨0, by simp⟩
  · intro k hk
    rcases hb01 k with h | h
    · exact ⟨0, by simp [h]⟩
    · have hkS : k ∈ S := by
        by_contra hn
        have h0 := hbS k hn
        rw [h] at h0
        norm_num at h0
      have hkt : k ≤ t := by
        have hk' : k ≤ L * t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_contra hlt
        rw [not_le] at hlt
        exact hgap k hkS ⟨hlt, hk'⟩
      have hdvd : 2 ^ k ∣ m := (pow_dvd_pow 2 hkt).trans hm
      refine ⟨((m / 2 ^ k : ℕ) : ℤ), ?_⟩
      rw [h, Int.cast_natCast, Nat.cast_div hdvd (by positivity)]
      push_cast
      ring

end Ke2SparseCantor

open OMA.S_arxiv_2607_06773_c2 Ke2SparseCantor in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773_c2.main := by
  intro S hS x hx
  obtain ⟨_, _, b, hb01, hbS, hxeq⟩ := hx
  constructor
  · intro hirr n
    obtain ⟨t, ht1, hgap⟩ := hS (n + 1) (by omega)
    obtain ⟨M, hM⟩ := head_int hb01 hbS hgap (2 ^ t) dvd_rfl
    have hsplit := split hb01 ((n + 1) * t + 1)
    have he0 := tail_nonneg hb01 ((n + 1) * t + 1)
    have he1 := tail_le hb01 ((n + 1) * t + 1)
    set e := ∑' i, b (i + ((n + 1) * t + 1)) / 2 ^ (i + ((n + 1) * t + 1))
    set hd := ∑ k ∈ Finset.range ((n + 1) * t + 1), b k / 2 ^ k
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hhd : hd = (M : ℝ) / 2 ^ t := by
      rw [eq_div_iff h2t.ne']
      exact_mod_cast hM
    refine ⟨M, 2 ^ t, ?_, ?_, ?_⟩
    · exact one_lt_pow₀ (by norm_num) (by omega)
    · exact (irrational_iff_ne_rational x).mp hirr M (2 ^ t) (by positivity)
    · have hcast : (((2 : ℤ) ^ t : ℤ) : ℝ) = (2 : ℝ) ^ t := by push_cast; ring
      rw [hcast, ← hhd, hxeq, hsplit, add_sub_cancel_left, abs_of_nonneg he0]
      have hA : 2 * ((1 : ℝ) / 2) ^ ((n + 1) * t + 1) = ((1 : ℝ) / 2) ^ ((n + 1) * t) := by
        rw [pow_succ]
        ring
      have hB : ((1 : ℝ) / 2) ^ ((n + 1) * t) < ((1 : ℝ) / 2) ^ (t * n) := by
        apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hC : ((1 : ℝ) / 2) ^ (t * n) = 1 / ((2 : ℝ) ^ t) ^ n := by
        rw [pow_mul, div_pow, one_pow, one_div_pow]
      linarith
  · intro r hr heven hnorm
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h0 := hnorm 0 le_rfl (by exact_mod_cast (show 0 < r by omega))
    have hlt : 1 / (r : ℝ) < 3 / 4 := by
      rw [div_lt_div_iff₀ hr0 (by norm_num)]
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (h0.eventually (eventually_lt_nhds hlt))
    obtain ⟨t, ht1, hgap⟩ := hS (r * (N0 + 5)) (by nlinarith)
    -- digits at positions `n + 1` with `t ≤ n` and `r^(n+1) < 2^(L t)` vanish
    have key : ∀ n : ℕ, t ≤ n → r ^ (n + 1) < 2 ^ (r * (N0 + 5) * t) → digit r x n = 0 := by
      intro n htn hpow
      have h2r : 2 ∣ r := even_iff_two_dvd.mp heven
      have hdvd : 2 ^ t ∣ r ^ n := (pow_dvd_pow 2 htn).trans (pow_dvd_pow_of_dvd h2r n)
      obtain ⟨M, hM⟩ := head_int hb01 hbS hgap (r ^ n) hdvd
      have hsplit := split hb01 (r * (N0 + 5) * t + 1)
      have he0 := tail_nonneg hb01 (r * (N0 + 5) * t + 1)
      have he1 := tail_le hb01 (r * (N0 + 5) * t + 1)
      set e := ∑' i, b (i + (r * (N0 + 5) * t + 1)) / 2 ^ (i + (r * (N0 + 5) * t + 1))
      set hd := ∑ k ∈ Finset.range (r * (N0 + 5) * t + 1), b k / 2 ^ k
      have hM' : hd * (r : ℝ) ^ n = M := by exact_mod_cast hM
      have hA : 2 * ((1 : ℝ) / 2) ^ (r * (N0 + 5) * t + 1) =
          1 / (2 : ℝ) ^ (r * (N0 + 5) * t) := by
        rw [pow_succ, div_pow, one_pow]
        ring
      have hpowR : (r : ℝ) ^ (n + 1) < (2 : ℝ) ^ (r * (N0 + 5) * t) := by exact_mod_cast hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (r * (N0 + 5) * t) := by positivity
      have hrpos : (0 : ℝ) < (r : ℝ) ^ (n + 1) := by positivity
      have hsmall : e * (r : ℝ) ^ (n + 1) < 1 := by
        have h1 : e * (r : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ (r * (N0 + 5) * t) * (r : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hA ▸ he1) hrpos.le
        have h2 : 1 / (2 : ℝ) ^ (r * (N0 + 5) * t) * (r : ℝ) ^ (n + 1) < 1 := by
          rw [one_div, inv_mul_lt_iff₀ h2pos, mul_one]
          exact hpowR
        linarith
      have hfl : ⌊x * (r : ℝ) ^ (n + 1)⌋ = (r : ℤ) * M := by
        rw [Int.floor_eq_iff]
        have hx' : x * (r : ℝ) ^ (n + 1) = (r : ℝ) * M + e * (r : ℝ) ^ (n + 1) := by
          rw [hxeq, hsplit, ← hM', pow_succ]
          ring
        rw [hx']
        push_cast
        constructor
        · nlinarith [mul_nonneg he0 hrpos.le]
        · linarith
      unfold digit
      rw [hfl]
      simp
    set N := 4 * t + N0 with hNdef
    have hbig : r ^ N < 2 ^ (r * (N0 + 5) * t) := by
      have h1 : r ^ N < (2 ^ r) ^ N := Nat.pow_lt_pow_left r.lt_two_pow_self (by omega)
      have h2 : (2 ^ r) ^ N ≤ 2 ^ (r * (N0 + 5) * t) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by norm_num)
        have : N ≤ (N0 + 5) * t := by rw [hNdef]; nlinarith
        calc r * N ≤ r * ((N0 + 5) * t) := Nat.mul_le_mul_left r this
          _ = r * (N0 + 5) * t := by ring
      omega
    have hsub : Finset.Ico t N ⊆ (Finset.range N).filter (fun n => digit r x n = 0) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hn.2, key n hn.1 ?_⟩
      have : r ^ (n + 1) ≤ r ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcard : 3 * t + N0 ≤ ((Finset.range N).filter (fun n => digit r x n = 0)).card := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    have hfreq := hN0 N (by omega)
    have hcardR : ((3 * t + N0 : ℕ) : ℝ) ≤
        (((Finset.range N).filter (fun n => digit r x n = 0)).card : ℝ) := by
      exact_mod_cast hcard
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    rw [div_lt_iff₀ hNpos] at hfreq
    have hNR : (N : ℝ) = 4 * (t : ℝ) + N0 := by rw [hNdef]; push_cast; ring
    push_cast at hcardR
    have hN0R : (0 : ℝ) ≤ N0 := by positivity
    linarith
