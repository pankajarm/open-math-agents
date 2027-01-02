import OMAStatements.S_mo_215710_c2
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_215710_c2

private def upper {Ω : Type} (E : Nat → Nat → Ω → Prop) (n : Nat) (w : Ω) :=
  ∃ i j, i < j ∧ j < n ∧ E i j w

private def row {Ω : Type} (E : Nat → Nat → Ω → Prop) (n k : Nat) (w : Ω) :=
  upper E n w ∨ ∃ i, i < k ∧ E i n w

theorem OMA.solution : type_of% @OMA.S_mo_215710_c2.main := by
  intro K Ω _ _ _ P d t p r N mono modular ht hN hs hd hm hj
  let E := tail d t
  have grow (n k : Nat) (hn : 2 ≤ n) (hn' : n < N) (hk : k ≤ n) :
      P (row E n k) ≤ P (upper E n) + (k : K)*(p-r) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      apply mono
      rintro w (h | ⟨i,hi,_⟩)
      · exact h
      · omega
    | succ k ih =>
      have h1 : P (row E n (k+1)) ≤ P (fun w => row E n k w ∨ E k n w) := by
        apply mono
        rintro w (h | ⟨i,hi,he⟩)
        · exact Or.inl (Or.inl h)
        by_cases h : i = k
        · subst i; exact Or.inr he
        · exact Or.inl (Or.inr ⟨i,by omega,he⟩)
      have h2 : r ≤ P (fun w => row E n k w ∧ E k n w) := by
        apply le_trans (hj k n (by omega) hn')
        apply mono
        rintro w ⟨h,he⟩
        exact ⟨Or.inl ⟨0,1,by omega,by omega,h⟩,he⟩
      have h3 : P (E k n) ≤ p := hm _ _ (by omega) hn'
      rw [Nat.cast_succ]
      linarith only [h1,h2,h3,modular (row E n k) (E k n),ih (by omega)]
  have bound (n : Nat) (hn : 2 ≤ n) (hn' : n ≤ N) :
      2 * P (upper E n) ≤ 2*p + ((n : K)*(n-1)-2)*(p-r) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hb : n = 1
      · subst n
        have h : P (upper E 2) ≤ p := by
          apply le_trans _ (hm 0 1 (by omega) (by omega))
          apply mono
          rintro w ⟨i,j,hij,hj',he⟩
          have hi : i = 0 := by omega
          have hj0 : j = 1 := by omega
          subst i; subst j; exact he
        change 2 * P (upper E 2) ≤ 2*p + (((2 : Nat) : K)*(2-1)-2)*(p-r)
        rw [Nat.cast_ofNat]
        linarith only [h]
      have h : P (upper E (n+1)) ≤ P (row E n n) := by
        apply mono
        rintro w ⟨i,j,hij,hj',he⟩
        by_cases e : j = n
        · subst j; exact Or.inr ⟨i,hij,he⟩
        · exact Or.inl ⟨i,j,hij,by omega,he⟩
      rw [Nat.cast_succ]
      linarith only [h,grow n n (by omega) (by omega) (by omega),
        ih (by omega) (by omega)]
  have h : P (maximumTail d t N) ≤ P (upper E N) := by
    apply mono
    rintro w ⟨i,j,hi,hj',he⟩
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact ⟨i,j,h,hj',he⟩
    · subst j
      simp [tail,hd w i hi,not_le.mpr ht] at he
    · unfold tail at he
      rw [hs w i j hi hj'] at he
      exact ⟨j,i,h,hi,he⟩
  linarith only [h,bound N hN le_rfl]
