import OMAStatements.S_oeis_a277623_c2
import Mathlib

namespace A277623Proof
open OMA.S_oeis_a277623_c2

theorem step {n : ℕ} {U : Finset ℕ} {T D : ℕ} (c T' D' : ℕ) (h : greedyState n = ⟨U, T, D⟩)
    (hc : 0 < c ∧ c ∉ U ∧ (consume T c).isSome = true ∧ (consumeDigits D c).isSome = true)
    (hlt : ∀ k < c, ¬ (0 < k ∧ k ∉ U ∧ (consume T k).isSome = true ∧ (consumeDigits D k).isSome = true))
    (hT : (consume T c).getD 0 = T') (hD : (consumeDigits D c).getD 0 = D') :
    greedyState (n + 1) = ⟨insert c U, T', D'⟩ := by
  have hs : sInf {k : ℕ | 0 < k ∧ k ∉ U ∧ (consume T k).isSome = true ∧
      (consumeDigits D k).isSome = true} = c :=
    le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ fun k hk => not_lt.1 fun hk' => hlt k hk' hk)
  simp only [greedyState, h, hs, hT, hD]

theorem s0 : greedyState 0 = ⟨{1}, 1, 1⟩ := rfl

theorem s1 : greedyState 1 = ⟨{2, 1}, 0, 0⟩ :=
  step (n := 0) 2 0 0 s0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s2 : greedyState 2 = ⟨{3, 2, 1}, 3, 3⟩ :=
  step (n := 1) 3 3 3 s1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s3 : greedyState 3 = ⟨{4, 3, 2, 1}, 2, 2⟩ :=
  step (n := 2) 4 2 2 s2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s4 : greedyState 4 = ⟨{6, 4, 3, 2, 1}, 1, 1⟩ :=
  step (n := 3) 6 1 1 s3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s5 : greedyState 5 = ⟨{8, 6, 4, 3, 2, 1}, 0, 0⟩ :=
  step (n := 4) 8 0 0 s4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s6 : greedyState 6 = ⟨{5, 8, 6, 4, 3, 2, 1}, 5, 5⟩ :=
  step (n := 5) 5 5 5 s5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s7 : greedyState 7 = ⟨{20, 5, 8, 6, 4, 3, 2, 1}, 4, 3⟩ :=
  step (n := 6) 20 4 3 s6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s8 : greedyState 8 = ⟨{22, 20, 5, 8, 6, 4, 3, 2, 1}, 3, 1⟩ :=
  step (n := 7) 22 3 1 s7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s9 : greedyState 9 = ⟨{210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 2, 0⟩ :=
  step (n := 8) 210 2 0 s8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s10 : greedyState 10 = ⟨{10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 1, 0⟩ :=
  step (n := 9) 10 1 0 s9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s11 : greedyState 11 = ⟨{12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 0, 0⟩ :=
  step (n := 10) 12 0 0 s10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s12 : greedyState 12 = ⟨{7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 7, 7⟩ :=
  step (n := 11) 7 7 7 s11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s13 : greedyState 13 = ⟨{24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 6, 5⟩ :=
  step (n := 12) 24 6 5 s12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s14 : greedyState 14 = ⟨{26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 5, 3⟩ :=
  step (n := 13) 26 5 3 s13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s15 : greedyState 15 = ⟨{28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 4, 1⟩ :=
  step (n := 14) 28 4 1 s14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s16 : greedyState 16 = ⟨{212, 28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 3, 0⟩ :=
  step (n := 15) 212 3 0 s15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s17 : greedyState 17 = ⟨{14, 212, 28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 2, 0⟩ :=
  step (n := 16) 14 2 0 s16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s18 : greedyState 18 = ⟨{16, 14, 212, 28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 1, 0⟩ :=
  step (n := 17) 16 1 0 s17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s19 : greedyState 19 = ⟨{18, 16, 14, 212, 28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 0, 0⟩ :=
  step (n := 18) 18 0 0 s18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem s20 : greedyState 20 = ⟨{9, 18, 16, 14, 212, 28, 26, 24, 7, 12, 10, 210, 22, 20, 5, 8, 6, 4, 3, 2, 1}, 9, 9⟩ :=
  step (n := 19) 9 9 9 s19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem no_odd_pair (d : ℕ) (hd : d < 10) (hodd : d % 2 = 1) (need : ℕ) :
    consumeDigits need (10 + d) = none := by
  have : Nat.digits 10 (10 + d) = [d, 1] := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : (10 + d) % 10 = d := by omega
    have h2 : (10 + d) / 10 = 1 := by omega
    rw [h1, h2]; norm_num
  have ho : Odd d := Nat.odd_iff.mpr hodd
  have he : ¬ Even d := Nat.not_even_iff_odd.mpr ho
  unfold consumeDigits
  rw [this]
  by_cases hn : need = 0
  · simp [consume, hn, he]
  · simp [consume, hn]

theorem never (k : ℕ) (hk : ∀ need, consumeDigits need k = none) (hk1 : k ≠ 1) (hk0 : k ≠ 0) :
    ∀ n, k ∉ (greedyState n).used := by
  intro n
  induction n with
  | zero => simp [greedyState, hk1]
  | succ n ih =>
    simp only [greedyState, Finset.mem_insert, not_or]
    refine ⟨?_, ih⟩
    intro heq
    by_cases hne : ({k : ℕ | 0 < k ∧ k ∉ (greedyState n).used ∧
        (consume (greedyState n).evenTermsDue k).isSome = true ∧
        (consumeDigits (greedyState n).evenDigitsDue k).isSome = true} : Set ℕ).Nonempty
    · have hm := Nat.sInf_mem hne
      rw [← heq] at hm
      have := hm.2.2.2
      rw [hk] at this
      simp at this
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at heq
      exact hk0 heq

end A277623Proof

open OMA.S_oeis_a277623_c2 A277623Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a277623_c2.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine ⟨20, ?_⟩
    rw [s20]
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact never 11 (no_odd_pair 1 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    · exact never 13 (no_odd_pair 3 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    · exact never 15 (no_odd_pair 5 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    · exact never 17 (no_odd_pair 7 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    · exact never 19 (no_odd_pair 9 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
