import OMAStatements.S_oeis_a214555_c2
import Mathlib

namespace A214555Pf

open OMA.S_oeis_a214555_c2

/-- A repdigit, with its value read in the rationals. -/
lemma repq (k d : ℕ) : (Nat.ofDigits (10 : ℚ) (List.replicate k d)) = d * (10 ^ k - 1) / 9 := by
  induction k with
  | zero => simp [Nat.ofDigits]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits, ih, pow_succ]
    ring

/-- The value of the `n`-th term, with `T = 10^(n+1)`. -/
lemma a_val (n : ℕ) : (a n : ℚ) = 5 * (10 ^ (n + 1) - 1) * ((10 ^ (n + 1)) ^ 2 - 1) / 9 := by
  unfold a digitList
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc, List.singleton_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, List.length_cons,
    List.length_nil]
  push_cast
  rw [repq, repq, repq]
  push_cast
  ring

/-- The sorted digit lists. -/
def up (n : ℕ) : List ℕ :=
  List.replicate (n + 1) 4 ++ List.replicate (n + 1) 5 ++ List.replicate (n + 1) 9

def down (n : ℕ) : List ℕ :=
  List.replicate (n + 1) 9 ++ List.replicate (n + 1) 5 ++ List.replicate (n + 1) 4

lemma digits_a (n : ℕ) : Nat.digits 10 (a n) = (digitList n).reverse := by
  unfold a
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro l hl
    simp only [digitList, List.mem_reverse, List.mem_append, List.mem_replicate,
      List.mem_singleton] at hl
    omega
  · intro h
    have hm := List.getLast_mem h
    generalize (digitList n).reverse.getLast h = x at hm ⊢
    simp only [digitList, List.mem_reverse, List.mem_append, List.mem_replicate,
      List.mem_singleton] at hm
    omega

lemma perm_up (n : ℕ) : (digitList n).reverse.Perm (up n) := by
  rw [List.perm_iff_count]
  intro x
  simp only [digitList, up, List.count_reverse, List.count_append, List.count_replicate,
    List.count_singleton]
  by_cases h4 : x = 4
  · subst h4; simp <;> omega
  by_cases h5 : x = 5
  · subst h5; simp <;> omega
  by_cases h9 : x = 9
  · subst h9; simp
  · simp [Ne.symm h4, Ne.symm h5, Ne.symm h9]

lemma perm_down (n : ℕ) : (digitList n).reverse.Perm (down n) := by
  refine (perm_up n).trans ?_
  rw [List.perm_iff_count]
  intro x
  simp only [up, down, List.count_append]
  omega

lemma pw_up (n : ℕ) : (up n).Pairwise (· ≤ ·) := by
  unfold up
  simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append, List.mem_replicate]
  refine ⟨⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩ <;> intro a ha b hb <;> omega

lemma pw_down (n : ℕ) : (down n).Pairwise (· ≥ ·) := by
  unfold down
  simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append, List.mem_replicate]
  refine ⟨⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩ <;> intro a ha b hb <;> omega

lemma sort_up (n : ℕ) : (Nat.digits 10 (a n)).insertionSort (· ≤ ·) = up n := by
  rw [digits_a]
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (pw_up n)
    ((List.perm_insertionSort _ _).trans (perm_up n))

lemma sort_down (n : ℕ) : (Nat.digits 10 (a n)).insertionSort (· ≥ ·) = down n := by
  rw [digits_a]
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (pw_down n)
    ((List.perm_insertionSort _ _).trans (perm_down n))

lemma up_val (n : ℕ) : ((Nat.ofDigits 10 (up n) : ℕ) : ℚ) =
    (4 + 5 * 10 ^ (n + 1) + 9 * (10 ^ (n + 1)) ^ 2) * (10 ^ (n + 1) - 1) / 9 := by
  unfold up
  simp only [Nat.ofDigits_append, List.length_replicate, List.length_append]
  push_cast
  rw [repq, repq, repq]
  push_cast
  ring

lemma down_val (n : ℕ) : ((Nat.ofDigits 10 (down n) : ℕ) : ℚ) =
    (9 + 5 * 10 ^ (n + 1) + 4 * (10 ^ (n + 1)) ^ 2) * (10 ^ (n + 1) - 1) / 9 := by
  unfold down
  simp only [Nat.ofDigits_append, List.length_replicate, List.length_append]
  push_cast
  rw [repq, repq, repq]
  push_cast
  ring

lemma kap_fix (n : ℕ) : kap (a n) = a n := by
  unfold kap
  rw [sort_up, sort_down]
  have hT : (10 : ℚ) ≤ 10 ^ (n + 1) := by
    calc (10 : ℚ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle : Nat.ofDigits 10 (down n) ≤ Nat.ofDigits 10 (up n) := by
    have h : ((Nat.ofDigits 10 (down n) : ℕ) : ℚ) ≤ ((Nat.ofDigits 10 (up n) : ℕ) : ℚ) := by
      rw [up_val, down_val]
      have h1 : (0 : ℚ) ≤ 10 ^ (n + 1) - 1 := by linarith
      have h2 : (0 : ℚ) ≤ 5 * ((10 ^ (n + 1)) ^ 2 - 1) := by nlinarith
      have := mul_nonneg h2 h1
      rw [div_le_div_iff_of_pos_right (by norm_num)]
      nlinarith
    exact_mod_cast h
  have : ((Nat.ofDigits 10 (up n) - Nat.ofDigits 10 (down n) : ℕ) : ℚ) = (a n : ℚ) := by
    rw [Nat.cast_sub hle, up_val, down_val, a_val]
    ring
  exact_mod_cast this

lemma rec_a (n : ℕ) :
    (a (n + 4) : ℤ) = 1111 * a (n + 3) - 112110 * a (n + 2) + 1111000 * a (n + 1)
      - 1000000 * a n := by
  have h : ((a (n + 4) : ℤ) : ℚ) = (((1111 * a (n + 3) - 112110 * a (n + 2) +
      1111000 * a (n + 1) - 1000000 * a n : ℤ)) : ℚ) := by
    push_cast
    rw [a_val, a_val, a_val, a_val, a_val]
    ring
  exact_mod_cast h

lemma hasler (n : ℕ) (hn : 1 ≤ n) :
    (a (n - 1) : ℚ) = (((100 : ℚ) ^ n + 10 ^ n + 1) * (10 ^ n - 2) + 3) * 5 / 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, a_val]
  have : (100 : ℚ) ^ (k + 1) = (10 ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]
  ring

end A214555Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a214555_c2.main :=
  ⟨A214555Pf.rec_a, A214555Pf.kap_fix, A214555Pf.hasler⟩
