import OMAStatements.S_oeis_a383650_c2
import Mathlib

open OMA.S_oeis_a383650_c2

namespace OMA_P_a383650

open Classical

theorem six_dvd (k : ℕ) (h : TwinAvg k) (h4 : k ≠ 4) : 6 ∣ k := by
  obtain ⟨h1, h2, hk⟩ := h
  have e1 : k - 1 = 2 ∨ (k - 1) % 2 = 1 := h1.eq_two_or_odd
  have e2 : k + 1 = 2 ∨ (k + 1) % 2 = 1 := h2.eq_two_or_odd
  have t1 : (k - 1) % 3 ≠ 0 ∨ k - 1 = 3 := by
    by_cases hd : 3 ∣ k - 1
    · right
      rcases h1.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    · left; omega
  have t2 : (k + 1) % 3 ≠ 0 ∨ k + 1 = 3 := by
    by_cases hd : 3 ∣ k + 1
    · right
      rcases h2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    · left; omega
  have n3 : k - 1 ≠ 2 := by
    intro h
    have : k + 1 = 4 := by omega
    rw [this] at h2; norm_num at h2
  have := h1.two_le
  rw [Nat.dvd_iff_mod_eq_zero]
  have hm : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : k % 6
  · rfl
  all_goals exfalso
  all_goals rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases t1 with t1 | t1 <;>
    rcases t2 with t2 | t2 <;> omega

theorem abundant_six_mul (m : ℕ) (hm : 2 ≤ m) : Nat.Abundant (6 * m) := by
  unfold Nat.Abundant
  have hsub : ({1, m, 2 * m, 3 * m} : Finset ℕ) ⊆ Nat.properDivisors (6 * m) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨6, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
  have hs := Finset.sum_le_sum_of_subset hsub (f := fun i => i)
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hs
  omega

theorem in4 : InSeq 4 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, 4, by decide, by norm_num, by norm_num, by norm_num⟩

theorem in6 : InSeq 6 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, 2, by decide, by norm_num, by norm_num, by norm_num⟩

theorem in12 : InSeq 12 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, 1, by decide, by norm_num, by norm_num, by norm_num⟩

theorem not_twin (k : ℕ) (hk : k < 12) (h4 : k ≠ 4) (h6 : k ≠ 6) : ¬ TwinAvg k := by
  rintro ⟨h1, h2, h3⟩
  interval_cases k
  all_goals first
    | omega
    | (revert h1 h2; norm_num)

theorem filt (n : ℕ) (hn : n ≤ 12) :
    (Finset.range n).filter InSeq = (Finset.range n).filter (fun k => k = 4 ∨ k = 6) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hs⟩
    refine ⟨hk, ?_⟩
    by_contra hc
    push Not at hc
    exact not_twin k (by omega) hc.1 hc.2 hs.1
  · rintro ⟨hk, h | h⟩
    · subst h; exact ⟨hk, in4⟩
    · subst h; exact ⟨hk, in6⟩

theorem cnt (n : ℕ) (hn : n ≤ 12) :
    Nat.count InSeq n = ((Finset.range n).filter (fun k => k = 4 ∨ k = 6)).card := by
  rw [Nat.count_eq_card_filter_range, filt n hn]

end OMA_P_a383650

open OMA_P_a383650 in
open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a383650_c2.main := by
  refine ⟨?_, ?_, ?_, fun k hk h4 => six_dvd k hk.1 h4, ?_⟩
  · have h := Nat.nth_count in4
    rw [cnt 4 (by norm_num)] at h
    have hc : ((Finset.range 4).filter (fun k => k = 4 ∨ k = 6)).card = 0 := by decide
    rw [hc] at h
    simpa [a] using h
  · have h := Nat.nth_count in6
    rw [cnt 6 (by norm_num)] at h
    have hc : ((Finset.range 6).filter (fun k => k = 4 ∨ k = 6)).card = 1 := by decide
    rw [hc] at h
    simpa [a] using h
  · have h := Nat.nth_count in12
    rw [cnt 12 (by norm_num)] at h
    have hc : ((Finset.range 12).filter (fun k => k = 4 ∨ k = 6)).card = 2 := by decide
    rw [hc] at h
    simpa [a] using h
  · intro k hk h12
    obtain ⟨m, rfl⟩ := six_dvd k hk.1 (by omega)
    exact abundant_six_mul m (by omega)
