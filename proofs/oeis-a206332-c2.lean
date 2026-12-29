import OMAStatements.S_oeis_a206332_c2

/-!
Proof outline. Let H x be the binary digit of x just below the leading one (for x >= 2), so
the first letter of w(m) is H (m+1). H 2 = 0, H 3 = 1 and H x = H (x/2) for x >= 4. The
recursion a(2n) + 1 = 2(a(n) + 1), a(2n+1) + 1 = 2(a(n) + 1) + 1 shows that the numbers
a(n) + 1 are exactly the x >= 2 with H x = 0 (lemmas `range_zero` and `zero_range`), and every
x >= 2 has H x = 0 or H x = 1.
-/

namespace OMA.P_oeis_a206332_c2

open OMA.S_oeis_a206332_c2

def H (x : ℕ) : Option ℕ := ((Nat.digits 2 x).reverse).tail.head?

theorem word_head (m : ℕ) : (word m).head? = H (m + 1) := rfl

theorem tail_head {α : Type} (l : List α) (d : α) (h : 2 ≤ l.length) :
    (l ++ [d]).tail.head? = l.tail.head? := by
  match l, h with
  | a :: b :: r, _ => simp

theorem H_two : H 2 = some 0 := by
  simp [H]

theorem H_three : H 3 = some 1 := by
  simp [H]

theorem H_half (x : ℕ) (hx : 4 ≤ x) : H x = H (x / 2) := by
  unfold H
  have h1 : Nat.digits 2 x = x % 2 :: Nat.digits 2 (x / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  have h2 : Nat.digits 2 (x / 2) = x / 2 % 2 :: Nat.digits 2 (x / 2 / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  have h3 : Nat.digits 2 (x / 2 / 2) = x / 2 / 2 % 2 :: Nat.digits 2 (x / 2 / 2 / 2) :=
    Nat.digits_def' (by norm_num) (by omega)
  rw [h1, List.reverse_cons]
  apply tail_head
  rw [h2, h3]
  simp

theorem A_even (n : ℕ) (hn : 1 ≤ n) : A092754 (2 * n) = 2 * A092754 n + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 2 := ⟨2 * n - 2, by omega⟩
  rw [hk, A092754, ← hk]
  have h1 : 2 * n % 2 = 0 := by omega
  have h2 : 2 * n / 2 = n := by omega
  rw [if_pos h1, h2]

theorem A_odd (n : ℕ) (hn : 1 ≤ n) : A092754 (2 * n + 1) = 2 * A092754 n + 2 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 = k + 2 := ⟨2 * n - 1, by omega⟩
  rw [hk, A092754, ← hk]
  have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [if_neg h1, h2]

theorem A_one : A092754 1 = 1 := by
  rw [A092754]

theorem range_ge (n : ℕ) : 1 ≤ n → 2 ≤ A092754 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      rw [A_one]
    · have e : n = 2 * (n / 2) + n % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rw [h0, Nat.add_zero] at e
        rw [e, A_even _ (by omega)]
        omega
      · rw [h1] at e
        rw [e, A_odd _ (by omega)]
        omega

theorem range_zero (n : ℕ) : 1 ≤ n → H (A092754 n + 1) = some 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      rw [A_one]
      exact H_two
    · have e : n = 2 * (n / 2) + n % 2 := by omega
      have hy := range_ge (n / 2) (by omega)
      have ihy := ih (n / 2) (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · rw [h0, Nat.add_zero] at e
        rw [e, A_even _ (by omega), H_half _ (by omega)]
        have : (2 * A092754 (n / 2) + 1 + 1) / 2 = A092754 (n / 2) + 1 := by omega
        rw [this]
        exact ihy
      · rw [h1] at e
        rw [e, A_odd _ (by omega), H_half _ (by omega)]
        have : (2 * A092754 (n / 2) + 2 + 1) / 2 = A092754 (n / 2) + 1 := by omega
        rw [this]
        exact ihy

theorem zero_range (x : ℕ) : 2 ≤ x → H x = some 0 → ∃ n, 1 ≤ n ∧ A092754 n + 1 = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hH
    rcases Nat.lt_or_ge x 4 with h | h
    · rcases Nat.lt_or_ge x 3 with h3 | h3
      · have : x = 2 := by omega
        subst this
        exact ⟨1, le_refl 1, by rw [A_one]⟩
      · have : x = 3 := by omega
        subst this
        rw [H_three] at hH
        exact absurd hH (by decide)
    · rw [H_half x h] at hH
      obtain ⟨n, hn, hA⟩ := ih (x / 2) (by omega) (by omega) hH
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · exact ⟨2 * n, by omega, by rw [A_even n hn]; omega⟩
      · exact ⟨2 * n + 1, by omega, by rw [A_odd n hn]; omega⟩

theorem H_cases (x : ℕ) : 2 ≤ x → H x = some 0 ∨ H x = some 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.lt_or_ge x 4 with h | h
    · rcases Nat.lt_or_ge x 3 with h3 | h3
      · have : x = 2 := by omega
        subst this
        exact Or.inl H_two
      · have : x = 3 := by omega
        subst this
        exact Or.inr H_three
    · rw [H_half x h]
      exact ih (x / 2) (by omega) (by omega)

theorem main' :
    A206332 = {m : ℕ | 0 < m ∧ (word m).head? = some 1} := by
  ext m
  simp only [A206332, Set.mem_setOf_eq, word_head]
  constructor
  · rintro ⟨hm, hne⟩
    refine ⟨hm, ?_⟩
    rcases H_cases (m + 1) (by omega) with h0 | h1
    · obtain ⟨n, hn, hA⟩ := zero_range (m + 1) (by omega) h0
      exact absurd (by omega) (hne n hn)
    · exact h1
  · rintro ⟨hm, h1⟩
    refine ⟨hm, ?_⟩
    intro n hn hA
    have h0 := range_zero n hn
    rw [hA, h1] at h0
    exact absurd h0 (by decide)

end OMA.P_oeis_a206332_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a206332_c2.main := OMA.P_oeis_a206332_c2.main'
