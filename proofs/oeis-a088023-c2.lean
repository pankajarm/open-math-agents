import OMAStatements.S_oeis_a088023_c2

-- Part (i) uses the proof of PR 219026 by para1lel (proofs/oeis-a088023.lean on upstream main), namespaces renamed.

open OMA.S_oeis_a088023_c2

lemma step_length (L : List ℕ) : (step L).length = 2 * L.length := by
  simp [step]
  omega

lemma block_length (k : ℕ) : (block k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [block, step_length, ih, Nat.pow_succ]
    omega

lemma step_getElem_left (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (step L)[i]'(by rw [step_length]; omega) = L[i] := by
  simp [step, List.getElem_append_left hi]

lemma step_getElem_right (L : List ℕ) (j : ℕ) (hj : j < L.length) :
    (step L)[L.length + j]'(by rw [step_length]; omega) =
      L[L.length - 1 - j]'(by omega) + (j + 1) := by
  simp only [step]
  rw [List.getElem_append_right (by omega)]
  have hsub : L.length + j - L.length = j := by omega
  simp only [hsub, List.getElem_map, List.getElem_zipIdx, List.getElem_reverse]
  omega

lemma block_getElem_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : ℕ) (hi : i < (block k₁).length) :
    (block k₂)[i]'(by
      rw [block_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hk)) =
      (block k₁)[i] := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    exact step_getElem_left (block m) i (by
      rw [block_length] at hi ⊢
      exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hm))

lemma step_bound (L : List ℕ) (hL : 0 < L.length)
    (ih : ∀ i (hi : i + 1 < L.length), L[i] ≤ L[i + 1] ∧ L[i + 1] ≤ L[i] + 1) :
    ∀ i (hi : i + 1 < (step L).length),
      (step L)[i] ≤ (step L)[i + 1] ∧ (step L)[i + 1] ≤ (step L)[i] + 1 := by
  intro i hi
  rw [step_length] at hi
  by_cases h1 : i + 1 < L.length
  · rw [step_getElem_left L i (by omega), step_getElem_left L (i + 1) h1]
    exact ih i h1
  · by_cases h2 : i + 1 = L.length
    · have edge := step_getElem_right L 0 hL
      simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add] at edge
      rw [step_getElem_left L i (by omega)]
      simp only [← h2, Nat.add_sub_cancel] at edge
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : L.length ≤ i)
      have right := step_getElem_right L (j + 1) (by omega)
      simp only [← Nat.add_assoc] at right
      rw [step_getElem_right L j (by omega), right]
      have adj := ih (L.length - 1 - (j + 1)) (by omega)
      simp only [show L.length - 1 - (j + 1) + 1 = L.length - 1 - j by omega] at adj
      omega

lemma block_bound (k : ℕ) :
    ∀ i (hi : i + 1 < (block k).length),
      (block k)[i] ≤ (block k)[i + 1] ∧ (block k)[i + 1] ≤ (block k)[i] + 1 := by
  induction k with
  | zero =>
    intro i hi
    simp [block] at hi
  | succ k ih =>
    apply step_bound (block k)
    · rw [block_length]; exact Nat.two_pow_pos k
    · exact ih

lemma term_in_block (n k : ℕ) (hk : Nat.log2 (n + 1) + 1 ≤ k)
    (hi : n < (block k).length) : a (n + 1) = (block k)[n] := by
  have hs : n < (block (Nat.log2 (n + 1) + 1)).length := by
    rw [block_length]; have := Nat.lt_log2_self (n := n + 1); omega
  rw [block_getElem_le hk n hs]
  simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]

theorem part_one : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) := by
  rintro (_ | n) hn
  · omega
  let k := max (Nat.log2 (n + 1) + 1) (Nat.log2 (n + 2) + 1)
  have hk : Nat.log2 (n + 2) + 1 ≤ k := Nat.le_max_right _ _
  have hi : n + 1 < (block k).length := by
    rw [block_length]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have := Nat.lt_log2_self (n := n + 2)
    omega
  rw [term_in_block n k (Nat.le_max_left _ _) (by omega), term_in_block (n + 1) k hk hi]
  exact (block_bound k n hi).1

-- Parts (ii) and (iii), new here.

open Classical in
lemma memS_two_mul (m : ℕ) (hm : 0 < m) : A091072 (2 * m) ↔ A091072 m := by
  haveI : NeZero m := ⟨by omega⟩
  unfold A091072
  rw [jacobiSym.mul_right, show jacobiSym (-1) 2 = 1 by rw [jacobiSym.mod_left]; norm_num, one_mul]
  constructor
  · rintro ⟨_, h⟩; exact ⟨hm, h⟩
  · rintro ⟨_, h⟩; exact ⟨by omega, h⟩

lemma memS_odd (m : ℕ) (ho : m % 2 = 1) : A091072 m ↔ m % 4 = 1 := by
  unfold A091072
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr ho)]
  have : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases this with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]; simp [h]; omega
  · rw [ZMod.χ₄_nat_three_mod_four h]; simp [h]

lemma memS_pow (k : ℕ) : A091072 (2 ^ k) := by
  induction k with
  | zero => exact (memS_odd 1 rfl).mpr rfl
  | succ k ih =>
    rw [pow_succ, mul_comm]
    exact (memS_two_mul _ (Nat.two_pow_pos k)).mpr ih

lemma memS_pair (k : ℕ) : ∀ t, 0 < t → t < 2 ^ k → (A091072 (2 ^ k + t) ↔ ¬ A091072 (2 ^ k - t)) := by
  induction k with
  | zero => intro t h1 h2; simp at h2; omega
  | succ k ih =>
    intro t h1 h2
    have hL : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [hL] at h2 ⊢
    have hp := Nat.two_pow_pos k
    rcases Nat.even_or_odd t with ⟨t', rfl⟩ | ho
    · rw [show 2 * 2 ^ k + (t' + t') = 2 * (2 ^ k + t') by ring,
        show 2 * 2 ^ k - (t' + t') = 2 * (2 ^ k - t') by omega,
        memS_two_mul _ (by omega), memS_two_mul _ (by omega)]
      exact ih t' (by omega) (by omega)
    · have ho' := Nat.odd_iff.mp ho
      rw [memS_odd _ (by omega), memS_odd _ (by omega)]
      omega

open Classical in
lemma count_interval (k : ℕ) : ∀ j, j < 2 ^ k →
    Nat.count A091072 (2 ^ k + j + 1) = Nat.count A091072 (2 ^ k - j) + j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.count_succ, Nat.sub_zero, if_pos (memS_pow k)]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have e1 : 2 ^ k + (j + 1) + 1 = (2 ^ k + j + 1) + 1 := by ring
    have e2 : 2 ^ k - j = (2 ^ k - (j + 1)) + 1 := by omega
    rw [e1, Nat.count_succ, h1, e2, Nat.count_succ]
    have hp := memS_pair k (j + 1) (by omega) hj
    rw [show 2 ^ k + j + 1 = 2 ^ k + (j + 1) by ring]
    by_cases hA : A091072 (2 ^ k + (j + 1))
    · rw [if_pos hA, if_neg (hp.mp hA)]; ring
    · rw [if_neg hA, if_pos (by by_contra hB; exact hA (hp.mpr hB))]; ring

open Classical in
lemma block_count (k : ℕ) : ∀ i (hi : i < (block k).length),
    (block k)[i] = 1 + Nat.count A091072 (i + 1) := by
  induction k with
  | zero =>
    intro i hi
    simp [block] at hi
    subst hi
    simp [block, Nat.count_succ, A091072]
  | succ k ih =>
    intro i hi
    have hlen := block_length k
    by_cases h1 : i < (block k).length
    · simp only [block]
      rw [step_getElem_left (block k) i h1]
      exact ih i h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
      have hj : j < (block k).length := by
        have := block_length (k + 1); rw [pow_succ] at this; omega
      simp only [block]
      rw [step_getElem_right (block k) j hj, ih _ (by omega), hlen]
      have := count_interval k j (by omega)
      rw [show 2 ^ k + j + 1 = 2 ^ k + j + 1 from rfl, this,
        show 2 ^ k - 1 - j + 1 = 2 ^ k - j by omega]
      ring

open Classical in
lemma a_count (n : ℕ) : a (n + 1) = 1 + Nat.count A091072 (n + 1) := by
  have hs : n < (block (Nat.log2 (n + 1) + 1)).length := by
    rw [block_length]; have := Nat.lt_log2_self (n := n + 1); omega
  rw [term_in_block n _ le_rfl hs, block_count _ n hs]

lemma S_infinite : (Set.ofPred A091072).Infinite := by
  have : Set.range (fun k : ℕ => 2 ^ k) ⊆ Set.ofPred A091072 := by
    rintro _ ⟨k, rfl⟩; exact memS_pow k
  exact Set.Infinite.mono this (Set.infinite_range_of_injective (Nat.pow_right_injective le_rfl))

theorem OMA.solution : type_of% @OMA.S_oeis_a088023_c2.main := by
  classical
  refine ⟨part_one, ?_, ?_⟩
  · rintro (_ | m) hm
    · omega
    · rw [a_count, a_count, Nat.count_succ]
      split_ifs <;> push_cast <;> simp
  · rintro (_ | m) hm
    · omega
    · simp only [Nat.add_sub_cancel]
      have hmem := Nat.nth_mem_of_infinite S_infinite m
      have hpos : 0 < Nat.nth A091072 m := hmem.1
      have hc := Nat.count_nth_of_infinite S_infinite m
      obtain ⟨s, hs⟩ : ∃ s, Nat.nth A091072 m = s + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hs] at hmem hc ⊢
      refine ⟨?_, ?_⟩
      · rw [a_count, hc]; ring
      · rw [a_count, Nat.count_succ, hc, if_pos hmem]; ring
