import OMAStatements.S_oeis_a342786
import Mathlib

namespace OMA.W279

open OMA.S_oeis_a342786

theorem sp_succ (n : ℕ) : sp (n + 1) = sp n + (if sMem n then 1 else 0) := by
  unfold sp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem tp_succ (n : ℕ) : tp (n + 1) = tp n + (if tMem n then 1 else 0) := by
  unfold tp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem sp_eq (n : ℕ) : sp n = n - (n + 2) / 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sp_succ, ih]
    by_cases h : sMem n <;> simp only [h, if_true, if_false] <;> unfold sMem at h <;> omega

theorem tp_eq (n : ℕ) : tp n = (n + 2) / 3 - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tp_succ, ih]
    by_cases h : tMem n <;> simp only [h, if_true, if_false] <;> unfold tMem at h <;> omega

theorem w_s (n : ℕ) (h1 : 1 ≤ n) (h : n % 3 ≠ 0) : w n = 0 :: w (sp n) := by
  match n, h1, h with
  | 1, _, _ => rw [show sp 1 = 0 by rw [sp_eq]]; rw [w, w]
  | k + 2, _, h =>
    rw [w]
    have h3 : k + 2 ≠ 3 := by omega
    have hs : sMem (k + 2) := ⟨by omega, h⟩
    simp [h3, hs]

theorem w_t (j : ℕ) : w (3 * (j + 1)) = 1 :: w j := by
  match j with
  | 0 => rw [w, w]; simp
  | k + 1 =>
    rw [show 3 * (k + 1 + 1) = (3 * k + 4) + 2 by ring, w]
    have h3 : 3 * k + 4 + 2 ≠ 3 := by omega
    have hs : ¬ sMem (3 * k + 4 + 2) := by unfold sMem; omega
    simp only [h3, hs, if_false]
    congr 2
    rw [tp_eq]; omega

theorem w_cases (n : ℕ) (h1 : 1 ≤ n) :
    (n % 3 ≠ 0 ∧ w n = 0 :: w (sp n)) ∨ (∃ j, n = 3 * (j + 1) ∧ w n = 1 :: w j) := by
  by_cases h : n % 3 = 0
  · right
    refine ⟨n / 3 - 1, by omega, ?_⟩
    rw [show n = 3 * (n / 3 - 1 + 1) by omega, w_t]
    congr 2
    omega
  · left
    exact ⟨h, w_s n h1 h⟩

theorem w_good : ∀ n, ∀ x ∈ w n, x < 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w]
    · rcases w_cases n hn with ⟨h, he⟩ | ⟨j, hj, he⟩
      · rw [he]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih _ (by rw [sp_eq]; omega) x hx
      · rw [he]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih _ (by omega) x hx

theorem w_inj : ∀ a b, w a = w b → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rfl
      · exfalso
        rcases w_cases b hb with ⟨_, he⟩ | ⟨j, _, he⟩ <;> rw [he] at hab <;> simp [w] at hab
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · exfalso
        rcases w_cases a ha with ⟨_, he⟩ | ⟨j, _, he⟩ <;> rw [he] at hab <;> simp [w] at hab
      · rcases w_cases a ha with ⟨h, he⟩ | ⟨j, hj, he⟩ <;>
          rcases w_cases b hb with ⟨h', he'⟩ | ⟨j', hj', he'⟩ <;>
          rw [he, he'] at hab <;> simp only [List.cons.injEq] at hab
        · have := ih _ (by rw [sp_eq]; omega) _ hab.2
          rw [sp_eq, sp_eq] at this
          omega
        · omega
        · omega
        · have := ih _ (by omega) _ hab.2
          omega

theorem w_surj : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → ∃ n, w n = l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp [w]⟩
  | cons x l ih =>
    intro hl
    obtain ⟨j, hj⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx : x < 2 := hl x List.mem_cons_self
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · refine ⟨j + 1 + j / 2, ?_⟩
      rw [w_s _ (by omega) (by omega), show sp (j + 1 + j / 2) = j by rw [sp_eq]; omega, hj]
    · exact ⟨3 * (j + 1), by rw [w_t, hj]⟩

theorem a_spec (n : ℕ) (hn : 1 ≤ n) :
    ∃ j, a n = 3 * (j + 1) ∧ w (3 * (j + 1)) = (Nat.digits 2 n).reverse := by
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have hlast := Nat.getLast_digit_ne_zero 2 (show n ≠ 0 by omega)
  have hlt : ∀ x ∈ Nat.digits 2 n, x < 2 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  obtain ⟨y, v, hyv⟩ : ∃ y v, (Nat.digits 2 n).reverse = y :: v := by
    cases h : (Nat.digits 2 n).reverse with
    | nil => simp at h; exact absurd h hne
    | cons y v => exact ⟨y, v, rfl⟩
  have hy : y = 1 := by
    have h1 : (Nat.digits 2 n).getLast hne = y := by
      rw [← List.head_reverse (by simpa using hne)]
      simp [hyv]
    have h2 := hlt ((Nat.digits 2 n).getLast hne) (List.getLast_mem hne)
    omega
  subst hy
  obtain ⟨j, hj⟩ := w_surj v (fun x hx => hlt x (by
    rw [← List.mem_reverse, hyv]; exact List.mem_cons_of_mem _ hx))
  have hw : w (3 * (j + 1)) = (Nat.digits 2 n).reverse := by rw [w_t, hj, hyv]
  refine ⟨j, ?_, hw⟩
  have hm : 3 * (j + 1) ∈ {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse} := ⟨by omega, hw⟩
  unfold a
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_, hm⟩
  intro m hm'
  exact (w_inj _ _ (hm'.2.trans hw.symm)).ge

theorem aux : Set.BijOn (fun n => a n / 3) (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, hj, _⟩ := a_spec n hn
    simp only [Set.mem_Ici] at hn ⊢
    rw [hj]; omega
  · intro n hn n' hn' heq
    obtain ⟨j, hj, hw⟩ := a_spec n hn
    obtain ⟨j', hj', hw'⟩ := a_spec n' hn'
    simp only [hj, hj'] at heq
    have hjj : j = j' := by omega
    subst hjj
    rw [hw] at hw'
    exact Nat.digits.injective 2 (List.reverse_injective hw')
  · intro k hk
    simp only [Set.mem_Ici] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    set l := w (3 * (j + 1)) with hl
    have hl1 : l = 1 :: w j := w_t j
    have hd : Nat.digits 2 (Nat.ofDigits 2 l.reverse) = l.reverse := by
      apply Nat.digits_ofDigits 2 (by norm_num)
      · intro x hx
        exact w_good _ x (List.mem_reverse.1 hx)
      · intro h
        rw [List.getLast_reverse]
        simp [hl1]
    have hn : 1 ≤ Nat.ofDigits 2 l.reverse := by
      by_contra h0
      rw [show Nat.ofDigits 2 l.reverse = 0 by omega] at hd
      simp [hl1] at hd
    refine ⟨Nat.ofDigits 2 l.reverse, hn, ?_⟩
    obtain ⟨j', hj', hw'⟩ := a_spec _ hn
    rw [hd, List.reverse_reverse] at hw'
    have := w_inj _ _ hw'
    simp only [hj']
    omega

end OMA.W279

theorem OMA.solution : type_of% @OMA.S_oeis_a342786.main := OMA.W279.aux
