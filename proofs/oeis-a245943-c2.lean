import OMAStatements.S_oeis_a245943_c2
import Mathlib

namespace F4P.A245943

open OMA.S_oeis_a245943_c2

/-- Some iterate f^[j] y with j at most n is below x. -/
def dropB (x : ℕ) : ℕ → ℕ → Bool
  | 0, y => y < x
  | n+1, y => y < x || dropB x n (f y)

/-- Each x = 2, ..., n + 1 drops below itself within 201 steps. -/
def checkUpTo : ℕ → Bool
  | 0 => true
  | n+1 => dropB (n+2) 200 (f (n+2)) && checkUpTo n

lemma f_pos (y : ℕ) (hy : 1 ≤ y) : 1 ≤ f y := by
  unfold f; split_ifs <;> omega

lemma iter_pos : ∀ n y : ℕ, 1 ≤ y → 1 ≤ f^[n] y := by
  intro n
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply]
    exact ih (f y) (f_pos y hy)

lemma dropB_sound (x : ℕ) : ∀ n y : ℕ, dropB x n y = true → ∃ j, f^[j] y < x := by
  intro n
  induction n with
  | zero => intro y h; simp only [dropB, decide_eq_true_eq] at h; exact ⟨0, h⟩
  | succ n ih =>
    intro y h
    simp only [dropB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih (f y) h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma check_sound : ∀ n : ℕ, checkUpTo n = true → ∀ x, 2 ≤ x → x ≤ n + 1 → ∃ j, f^[j] x < x := by
  intro n
  induction n with
  | zero => intro _ x h1 h2; omega
  | succ n ih =>
    intro h x h1 h2
    simp only [checkUpTo, Bool.and_eq_true] at h
    obtain ⟨hd, hc⟩ := h
    rcases Nat.lt_or_ge x (n + 2) with hx | hx
    · exact ih hc x h1 (by omega)
    · have hx2 : x = n + 2 := by omega
      subst hx2
      obtain ⟨j, hj⟩ := dropB_sound (n+2) 200 (f (n+2)) hd
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

lemma reach_of_drop (x : ℕ) (hx : 1 ≤ x) (hIH : ∀ y : ℕ, 1 ≤ y → y < x → ∃ k : ℕ, f^[k] y = 1)
    (j : ℕ) (hj : f^[j] x < x) : ∃ k : ℕ, f^[k] x = 1 := by
  obtain ⟨k, hk⟩ := hIH (f^[j] x) (iter_pos j x hx) hj
  exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩

lemma f_even (y : ℕ) (h : y % 2 = 0) : f y = y / 2 := by
  unfold f; split_ifs <;> omega

lemma f_odd (y : ℕ) (h : y % 2 = 1) : f y = 3 * y + 1 := by
  unfold f; split_ifs <;> omega

lemma drop_residue (x : ℕ) (hx : 2 ≤ x) (h7 : x % 16 ≠ 7) (h11 : x % 16 ≠ 11)
    (h15 : x % 16 ≠ 15) : ∃ j, f^[j] x < x := by
  rcases Nat.even_or_odd x with he | ho
  · have h2 : x % 2 = 0 := Nat.even_iff.mp he
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, f_even x h2]
    omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp ho
    by_cases h4 : x % 4 = 1
    · refine ⟨3, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [f_odd x h2, f_even (3 * x + 1) (by omega), f_even ((3 * x + 1) / 2) (by omega)]
      omega
    · have h3 : x % 16 = 3 := by omega
      refine ⟨6, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [f_odd x h2, f_even (3 * x + 1) (by omega), f_odd ((3 * x + 1) / 2) (by omega),
        f_even (3 * ((3 * x + 1) / 2) + 1) (by omega),
        f_even ((3 * ((3 * x + 1) / 2) + 1) / 2) (by omega),
        f_even ((3 * ((3 * x + 1) / 2) + 1) / 2 / 2) (by omega)]
      omega

lemma small_range : ∀ x : ℕ, 1 ≤ x → x ≤ 10000 → ∃ k : ℕ, f^[k] x = 1 := by
  have hc : checkUpTo 9999 = true := by decide +kernel
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; exact ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := check_sound 9999 hc x (by omega) (by omega)
      exact reach_of_drop x h1 (fun y hy hyx => ih y hyx hy (by omega)) j hj


lemma g_conj (y : ℕ) : g (y + 2) = f y + 2 := by
  unfold g f; split_ifs <;> omega

lemma g_iter (k : ℕ) : ∀ y : ℕ, g^[k] (y + 2) = f^[k] y + 2 := by
  induction k with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, g_conj, ih]

lemma g_iter' (x : ℕ) (hx : 2 ≤ x) (k : ℕ) : g^[k] x = f^[k] (x - 2) + 2 := by
  have e : x = (x - 2) + 2 := by omega
  rw [e, g_iter k (x - 2), Nat.add_sub_cancel]

lemma reach_iff (x : ℕ) (hx : 2 ≤ x) : (∃ k : ℕ, g^[k] x = 3) ↔ (∃ k : ℕ, f^[k] (x - 2) = 1) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [g_iter' x hx k] at hk
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [g_iter' x hx k, hk]⟩

end F4P.A245943

theorem OMA.solution : type_of% @OMA.S_oeis_a245943_c2.main := by
  refine ⟨F4P.A245943.g_iter', ?_, ?_⟩
  · intro x h1 h2
    rw [F4P.A245943.reach_iff x (by omega)]
    exact F4P.A245943.small_range (x - 2) (by omega) (by omega)
  · intro x h1 hIH h1' h9 h13
    rw [F4P.A245943.reach_iff x (by omega)]
    have hy : 1 ≤ x - 2 := by omega
    have hIH' : ∀ y : ℕ, 1 ≤ y → y < x - 2 → ∃ k : ℕ, OMA.S_oeis_a245943_c2.f^[k] y = 1 := by
      intro y hy1 hyx
      have := (F4P.A245943.reach_iff (y + 2) (by omega)).mp (hIH (y + 2) (by omega) (by omega))
      simpa using this
    rcases Nat.eq_or_lt_of_le hy with h | h
    · rw [← h]; exact ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := F4P.A245943.drop_residue (x - 2) (by omega) (by omega) (by omega) (by omega)
      exact F4P.A245943.reach_of_drop (x - 2) hy hIH' j hj
