import OMAStatements.S_oeis_a372287
import Mathlib

namespace W299A

open OMA.S_oeis_a372287

lemma oddPart_even {x : ℕ} (h0 : 0 < x) (h : x % 2 = 0) : oddPart x = oddPart (x / 2) := by
  rw [oddPart]; simp [h0, h]

lemma oddPart_odd {x : ℕ} (h : x % 2 = 1) : oddPart x = x := by
  rw [oddPart]; split_ifs with h1
  · omega
  · rfl

lemma oddPart_pos_odd : ∀ x, 0 < x → 0 < oddPart x ∧ oddPart x % 2 = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [oddPart_even hx h]; exact ih (x / 2) (by omega) (by omega)
    · rw [oddPart_odd h]; exact ⟨hx, h⟩

lemma reduced_odd (x : ℕ) : reduced x % 2 = 1 := (oddPart_pos_odd (3 * x + 1) (by omega)).2

def Q (x : ℕ) : Prop := ∃ t : ℕ, (collatzStep^[t]) x = 1

lemma Q_of_step (x : ℕ) (h : Q (collatzStep x)) : Q x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

lemma Q_of_oddPart : ∀ x, 0 < x → Q (oddPart x) → Q x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx hq
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [oddPart_even hx h] at hq
      apply Q_of_step
      have : collatzStep x = x / 2 := by simp [collatzStep, h]
      rw [this]; exact ih (x / 2) (by omega) (by omega) hq
    · rwa [oddPart_odd h] at hq

lemma Q_of_reduced (x : ℕ) (hx : x % 2 = 1) (h : Q (reduced x)) : Q x := by
  apply Q_of_step
  have : collatzStep x = 3 * x + 1 := by simp [collatzStep]; omega
  rw [this]; exact Q_of_oddPart _ (by omega) h

lemma Q_of_iter : ∀ n x, x % 2 = 1 → Q ((reduced^[n]) x) → Q x := by
  intro n
  induction n with
  | zero => intro x _ h; exact h
  | succ n ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    exact Q_of_reduced x hx (ih _ (reduced_odd x) h)

def P (x : ℕ) : Prop := ∃ n : ℕ, (reduced^[n]) (oddPart x) = 1

lemma P_of_step (x : ℕ) (hx : 0 < x) (h : P (collatzStep x)) : P x := by
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
  · have : collatzStep x = x / 2 := by simp [collatzStep, h2]
    rw [this] at h
    unfold P; rw [oddPart_even hx h2]; exact h
  · have : collatzStep x = 3 * x + 1 := by simp [collatzStep]; omega
    rw [this] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n + 1, ?_⟩
    rw [oddPart_odd h2, Function.iterate_succ_apply]
    exact hn

lemma oddPart_one : oddPart 1 = 1 := oddPart_odd (by norm_num)

lemma P_of_Q : ∀ t x, 0 < x → (collatzStep^[t]) x = 1 → P x := by
  intro t
  induction t with
  | zero => intro x _ h; simp at h; subst h; exact ⟨0, by simp [oddPart_one]⟩
  | succ t ih =>
    intro x hx h
    rw [Function.iterate_succ_apply] at h
    apply P_of_step x hx
    apply ih _ _ h
    unfold collatzStep; split_ifs <;> omega

lemma reduced_one : reduced 1 = 1 := by
  unfold reduced
  rw [oddPart_even (by norm_num) (by norm_num), oddPart_even (by norm_num) (by norm_num)]
  exact oddPart_one

lemma reduced_three : reduced 3 = 5 := by
  unfold reduced
  rw [oddPart_even (by norm_num) (by norm_num)]
  exact oddPart_odd (by norm_num)

lemma reduced_five : reduced 5 = 1 := by
  unfold reduced
  rw [oddPart_even (by norm_num) (by norm_num), oddPart_even (by norm_num) (by norm_num),
    oddPart_even (by norm_num) (by norm_num), oddPart_even (by norm_num) (by norm_num)]
  exact oddPart_one

end W299A

open OMA.S_oeis_a372287 W299A in
theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro hC k hk
    have hx : 0 < 2 * k - 1 := by omega
    obtain ⟨n, hn⟩ := P_of_Q _ _ hx (hC _ hx).choose_spec
    rw [oddPart_odd (by omega)] at hn
    refine ⟨n + 1, by omega, ?_⟩
    unfold entry
    simp only [Nat.add_sub_cancel, hn, reduced_one]
  · intro hCol x hx
    obtain ⟨ho, hodd⟩ := oddPart_pos_odd x hx
    apply Q_of_oddPart x hx
    obtain ⟨n, hn, he⟩ := hCol ((oddPart x + 1) / 2) (by omega)
    have hk : 2 * ((oddPart x + 1) / 2) - 1 = oddPart x := by omega
    unfold entry at he
    rw [hk] at he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at he
    rw [← Function.iterate_succ_apply' reduced m] at he
    apply Q_of_iter (m + 1) _ hodd
    have hv := reduced_odd ((reduced^[m]) (oddPart x))
    rw [← Function.iterate_succ_apply' reduced m] at hv
    set v := (reduced^[m + 1]) (oddPart x) with hvdef
    have : v = 1 ∨ v = 3 ∨ v = 5 := by omega
    rcases this with h | h | h
    · exact ⟨0, by simp [h]⟩
    · rw [h]; exact ⟨7, by decide⟩
    · rw [h]; exact ⟨5, by decide⟩
