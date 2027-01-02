import OMAStatements.S_oeis_a055938_c2

/-!
# Proof of `oeis-a055938-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a055938` by `@sntntHb`
(PR 10192), `@eliayousf` (PR 29449), `@MasonEAX1337` (PR 64698), `@ANaka` (receipt 30804),
`@scsa007316` (PR 224714), and `@Ixionnyu` (PR 385312).

1. The gap-invariant proof (adapted from `@Ixionnyu`, PR 385312, building on `@eliayousf`,
   `@MasonEAX1337`, `@ANaka`, and `@scsa007316`) establishes `b n = Nat.nth (· ∈ S) (n - 1)`
   for all `n ≥ 1` together with `c k < n ≤ c (k + 1)` and `b n = n + 2 * k + 1`.
2. Strong induction shows `bSelf n = b n` for all `n ≥ 1` (since `0 ∉ S`, any `m ∈ S` satisfies
   `Nat.count (· ∈ S) m < m`, so `m` already appears among `b 1, ..., b m`).
3. Induction shows `A080578 (n + 1) = bSelf n + 2` for all `n ≥ 1` (since `A080578 1 = 1 < n + 2`,
   membership of `n + 2` among `A080578 1, ..., A080578 (n + 1)` coincides with membership of
   `n` among `bSelf 1, ..., bSelf n`).
4. Strong induction gives `c m ≤ 2 * m - 1` for `m ≥ 1`, hence `n ≤ c (k + 1) ≤ 2 * k + 1`, so
   `2 * n ≤ b n`, yielding `2 * (n + 1) ≤ A080578 (n + 1)` and `a(n) = A080468(n + 1) + 2 * n`.
-/

namespace OMA_A055938_C2

open OMA.S_oeis_a055938_c2 Finset

private lemma c_eq (n : ℕ) : c n = c (n / 2) + n := by
  cases n with
  | zero => rfl
  | succ n => rw [c.eq_2]

private lemma c_strictMono : StrictMono c := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rw [c_eq a, c_eq b]
    apply Nat.add_lt_add_of_le_of_lt _ hab
    obtain e | lt : a / 2 = b / 2 ∨ a / 2 < b / 2 := by omega
    · rw [e]
    · exact (ih _ (by omega) lt).le

private lemma c_le_two_mul_pred (m : ℕ) (hm : 1 ≤ m) : c m ≤ 2 * m - 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [c_eq m]
    rcases eq_or_ne (m / 2) 0 with h0 | hpos
    · rw [h0, c.eq_1]
      omega
    · have hih := ih (m / 2) (by omega) (by omega)
      omega

private lemma gap_outside_range {k r : ℕ} (hlo : c k < r) (hhi : r < c (k + 1)) :
    r ∉ Set.range c := by
  rintro ⟨j, rfl⟩
  exact (c_strictMono.lt_iff_lt.1 hlo).not_ge
    (Nat.lt_succ_iff.1 (c_strictMono.lt_iff_lt.1 hhi))

private lemma b_gap (n : ℕ) :
    ∃ k : ℕ, c k < n + 1 ∧ n + 1 ≤ c (k + 1) ∧ b (n + 1) = (n + 1) + 2 * k + 1 := by
  classical
  induction n with
  | zero => exact ⟨0, by simp [c.eq_1], by rw [c_eq 1]; omega, by simp [b]⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi, hb⟩ := ih
    by_cases he : n + 1 = c (k + 1)
    · have hn : n + 1 ∉ S := fun h => h.2 ⟨k + 1, he.symm⟩
      have hnext : c (k + 1) < c (k + 1 + 1) := c_strictMono (by omega)
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [b.eq_3, if_neg hn, hb]
      omega
    · have hn : n + 1 ∈ S := ⟨by omega, gap_outside_range hlo (by omega)⟩
      refine ⟨k, by omega, by omega, ?_⟩
      rw [b.eq_3, if_pos hn, hb]
      omega

open Classical in
private lemma complement_rank {k x : ℕ} (lo : c k < x) (hi : x < c (k + 1)) :
    Nat.count (· ∈ S) x + (k + 1) = x := by
  classical
  have excluded : (range x).filter (fun t => t ∉ S) = (range (k + 1)).image c := by
    ext t
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨ht, h⟩
      have hr : t ∈ Set.range c := by
        cases t with
        | zero => exact ⟨0, c.eq_1⟩
        | succ t => exact Classical.byContradiction fun hn => h ⟨by omega, hn⟩
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, c_strictMono.lt_iff_lt.1 (ht.trans hi), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(c_strictMono.monotone (by omega : j ≤ k)).trans_lt lo,
        fun h => h.2 ⟨j, rfl⟩⟩
  rw [Nat.count_eq_card_filter_range]
  simpa only [excluded, card_image_of_injective _ c_strictMono.injective,
    card_range] using (range x).card_filter_add_card_filter_not (· ∈ S)

private lemma b_mem_S (n : ℕ) (hn : 1 ≤ n) : b n ∈ S := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, lo, hi, hb⟩ := b_gap m
  have h1 : c (2 * k + 1) < b (m + 1) := by
    rw [c_eq (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
    omega
  have h2 : b (m + 1) < c (2 * k + 1 + 1) := by
    rw [c_eq (2 * k + 1 + 1), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    omega
  exact ⟨by omega, gap_outside_range h1 h2⟩

private lemma part1 : ∀ n : ℕ, 1 ≤ n → b n = Nat.nth (fun m => m ∈ S) (n - 1) := by
  classical
  rintro (_ | n) hn
  · omega
  obtain ⟨k, lo, hi, hb⟩ := b_gap n
  have h1 : c (2 * k + 1) < b (n + 1) := by
    rw [c_eq (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
    omega
  have h2 : b (n + 1) < c (2 * k + 1 + 1) := by
    rw [c_eq (2 * k + 1 + 1), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    omega
  have hm : b (n + 1) ∈ S := ⟨by omega, gap_outside_range h1 h2⟩
  have rank := complement_rank h1 h2
  simpa only [show Nat.count (· ∈ S) (b (n + 1)) = n by omega, Nat.add_sub_cancel]
    using (Nat.nth_count (p := fun m => m ∈ S) hm).symm

private lemma count_lt_self_of_pos (x : ℕ) (hx : 1 ≤ x) :
    open Classical in Nat.count (fun m => m ∈ S) x < x := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have hsub : (range x).filter (fun m => m ∈ S) ⊂ range x := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    refine ⟨0, mem_range.mpr (by omega), ?_⟩
    simp [S]
  simpa using Finset.card_lt_card hsub

private lemma bSelf_eq_b (n : ℕ) (hn : 1 ≤ n) : bSelf n = b n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | m
    · simp [bSelf, b]
    rw [bSelf.eq_3, b.eq_3]
    have hprev : bSelf (m + 1) = b (m + 1) := ih (m + 1) (by omega) (by omega)
    have hiff : (∃ k : Fin (m + 1), bSelf (k.val + 1) = m + 1) ↔ m + 1 ∈ S := by
      constructor
      · rintro ⟨k, hk⟩
        rw [ih (k.val + 1) (by omega) (by omega)] at hk
        rw [← hk]
        exact b_mem_S (k.val + 1) (by omega)
      · intro hmS
        have hlt : Nat.count (fun t => t ∈ S) (m + 1) < m + 1 :=
          count_lt_self_of_pos (m + 1) (by omega)
        refine ⟨⟨Nat.count (fun t => t ∈ S) (m + 1), hlt⟩, ?_⟩
        rw [ih _ (by omega) (by omega), part1 _ (by omega)]
        simp only [Nat.add_sub_cancel]
        exact Nat.nth_count (p := fun t => t ∈ S) hmS
    rw [hprev]
    by_cases h : m + 1 ∈ S
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma part2 : ∀ n : ℕ, 1 ≤ n → bSelf n = Nat.nth (fun m => m ∈ S) (n - 1) := fun n hn =>
  (bSelf_eq_b n hn).trans (part1 n hn)

private lemma A080578_succ_eq (n : ℕ) (hn : 1 ≤ n) : A080578 (n + 1) = bSelf n + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · omega
    rcases n with _ | m
    · rw [A080578.eq_3, bSelf.eq_2]
      simp [A080578]
    rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, A080578.eq_3, bSelf.eq_3]
    have hprev : A080578 (m + 2) = bSelf (m + 1) + 2 := ih (m + 1) (by omega) (by omega)
    have hiff :
        (∃ k : Fin (m + 2), A080578 (k.val + 1) = m + 3) ↔
          (∃ k : Fin (m + 1), bSelf (k.val + 1) = m + 1) := by
      constructor
      · rintro ⟨⟨k, hklt⟩, hk⟩
        cases k with
        | zero =>
          simp [A080578] at hk
        | succ j =>
          have hj : j < m + 1 := by omega
          have hstep := ih (j + 1) (by omega) (by omega)
          refine ⟨⟨j, hj⟩, ?_⟩
          dsimp
          have h1 : A080578 (j + 1 + 1) = m + 3 := hk
          omega
      · rintro ⟨⟨j, hjlt⟩, hj⟩
        have hstep := ih (j + 1) (by omega) (by omega)
        dsimp at hj
        refine ⟨⟨j + 1, by omega⟩, ?_⟩
        change A080578 (j + 1 + 1) = m + 3
        omega
    rw [show m + 1 + 1 = m + 2 by omega] at hprev ⊢
    rw [show m + 2 + 1 = m + 3 by omega]
    by_cases h : ∃ k : Fin (m + 1), bSelf (k.val + 1) = m + 1
    · rw [if_pos (hiff.mpr h), if_pos h, hprev]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, hprev]

private lemma two_mul_le_b (n : ℕ) (hn : 1 ≤ n) : 2 * n ≤ b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, _, hhi, hb⟩ := b_gap m
  have hck := c_le_two_mul_pred (k + 1) (by omega)
  omega

private lemma part3 : ∀ n : ℕ, 1 ≤ n →
    Nat.nth (fun m => m ∈ S) (n - 1) + 2 = A080578 (n + 1) ∧
    Nat.nth (fun m => m ∈ S) (n - 1) = A080578 (n + 1) - 2 := by
  intro n hn
  have h1 := A080578_succ_eq n hn
  have h2 := part2 n hn
  omega

private lemma part4 : ∀ n : ℕ, 1 ≤ n →
    2 * (n + 1) ≤ A080578 (n + 1) ∧
    Nat.nth (fun m => m ∈ S) (n - 1) = A080468 (n + 1) + 2 * n := by
  intro n hn
  have h1 := A080578_succ_eq n hn
  have h2 := part2 n hn
  have h3 := bSelf_eq_b n hn
  have h4 := two_mul_le_b n hn
  unfold A080468
  omega

end OMA_A055938_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a055938_c2.main :=
  ⟨OMA_A055938_C2.part1, OMA_A055938_C2.part2, OMA_A055938_C2.part3, OMA_A055938_C2.part4⟩
