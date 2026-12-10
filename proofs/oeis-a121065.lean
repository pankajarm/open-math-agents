import OMAStatements.S_oeis_a121065
import Mathlib

namespace OMA.S_oeis_a121065.Pf

open OMA.S_oeis_a121065

lemma unit_small (k : ℕ) (hk : k < 10) : unitEs k ≤ 2 := by
  interval_cases k <;> decide

lemma unit_le (k : ℕ) : unitEs k ≤ 4 := by
  rcases lt_or_ge k 20 with hk | hk
  · interval_cases k <;> decide
  · unfold unitEs
    rw [List.getElem?_eq_none (by simp; omega)]
    simp

lemma tens_small (k : ℕ) (hk : k < 10) : tensEs k ≤ 2 := by
  interval_cases k <;> decide

lemma below_le (r : ℕ) (hr : r < 100) : belowHundredEs r ≤ 4 := by
  unfold belowHundredEs
  have h2 := tens_small (r / 10) (by omega)
  have h3 := unit_small (r % 10) (by omega)
  have h4 := unit_le r
  split_ifs <;> omega

lemma block_le (x : ℕ) : blockEs (x % 1000) ≤ 7 := by
  have hx : x % 1000 < 1000 := Nat.mod_lt _ (by norm_num)
  unfold blockEs
  have hb := below_le (x % 1000 % 100) (Nat.mod_lt _ (by norm_num))
  split_ifs with h
  · omega
  · have := unit_small (x % 1000 / 100) (by omega); omega

lemma low_le (m : ℕ) : lowEs m ≤ 57 := by
  simp only [lowEs, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have h0 := block_le (m / 1000 ^ 0)
  have h1 := block_le (m / 1000 ^ 1)
  have h2 := block_le (m / 1000 ^ 2)
  have h3 := block_le (m / 1000 ^ 3)
  have h4 := block_le (m / 1000 ^ 4)
  have h5 := block_le (m / 1000 ^ 5)
  have h6 := block_le (m / 1000 ^ 6)
  have h7 := block_le (m / 1000 ^ 7)
  simp only [show ¬ ((0:ℕ) = 7) by decide, show ¬ ((1:ℕ) = 7) by decide,
    show ¬ ((2:ℕ) = 7) by decide, show ¬ ((3:ℕ) = 7) by decide, show ¬ ((4:ℕ) = 7) by decide,
    show ¬ ((5:ℕ) = 7) by decide, show ¬ ((6:ℕ) = 7) by decide, false_and, if_false,
    true_and]
  split_ifs <;> omega

lemma higher_ge (i : ℕ) : ∀ fuel q : ℕ, 1 ≤ q → q < 1000 ^ fuel →
    1000 ≤ higherEs (fun _ => 1000) i fuel q := by
  intro fuel
  induction fuel generalizing i with
  | zero => intro q h1 h2; simp at h2; omega
  | succ fuel ih =>
    intro q h1 h2
    simp only [higherEs]
    split_ifs with hd
    · have := ih (i + 1) (q / 1000) (by omega)
        (by rw [pow_succ] at h2; omega)
      omega
    · omega

lemma lc_ne (m n : ℕ) (hn : 58 ≤ n) (hn2 : n < 1000) : letterCount (fun _ => 1000) m ≠ n := by
  unfold letterCount
  split_ifs with h0 h1
  · omega
  · have := low_le m; omega
  · have hq : 1 ≤ m / 1000 ^ 8 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have hq2 : m / 1000 ^ 8 < 1000 ^ (Nat.log 1000 m + 1) :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_pow_succ_log_self (by norm_num) m)
    have := higher_ge 8 _ _ hq hq2
    omega

lemma lw_zero (n : ℕ) (hn : 58 ≤ n) (hn2 : n < 1000) : leastWord (fun _ => 1000) n = 0 := by
  unfold leastWord
  have : {m | letterCount (fun _ => 1000) m = n} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact lc_ne m n hn hn2
  rw [this, Nat.sInf_empty]

lemma lc57 : letterCount (fun _ => 1000) 317317317317317317317317 = 57 := by decide

lemma lw57 : leastWord (fun _ => 1000) 57 ≠ 0 := by
  unfold leastWord
  intro h
  have hne : ({m | letterCount (fun _ => 1000) m = 57} : Set ℕ).Nonempty :=
    ⟨_, lc57⟩
  have := Nat.sInf_mem hne
  rw [h] at this
  simp [letterCount] at this

end OMA.S_oeis_a121065.Pf

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065.main) := by
  open OMA.S_oeis_a121065 OMA.S_oeis_a121065.Pf in
  intro h
  have := (h (fun _ => 1000)).1 65 (by norm_num)
  norm_num [lw_zero 65 (by norm_num) (by norm_num), lw_zero 64 (by norm_num) (by norm_num),
    lw_zero 58 (by norm_num) (by norm_num)] at this
  exact lw57 (by exact_mod_cast this)
