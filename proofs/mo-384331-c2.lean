import OMAStatements.S_mo_384331_c2
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_384331_c2 Equiv

private lemma large {a b c : ℕ} (h : b ≠ c) (x y : ℕ)
    (t : a + b + c < x ∨ a + b + c < y) :
    common a b c x y ↔ x = a ∨ y = a := by
  unfold common adj same
  omega

private lemma move (a p q : ℕ) (h : p ≠ q) :
    ∃ d, d ≠ a ∧ same (swap a d p) (swap a d q) p q := by
  by_cases e : a = p
  · subst p
    exact ⟨q, h.symm, Or.inr ⟨swap_apply_left .., swap_apply_right ..⟩⟩
  by_cases f : a = q
  · subst q
    exact ⟨p, h, Or.inr ⟨swap_apply_right .., swap_apply_left ..⟩⟩
  exact ⟨a + p + q + 1, by omega, Or.inl
    ⟨swap_apply_of_ne_of_ne (Ne.symm e) (by omega), swap_apply_of_ne_of_ne (Ne.symm f) (by omega)⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_384331_c2.main := by
  intro a b c _ _ h
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨a, a + b + c + n + 1, by omega, by omega, ?_⟩
    exact (large h _ _ (by omega)).mpr (Or.inl rfl)
  · rintro P ⟨sym, m, supp⟩
    let n := a + b + c + m
    have tail (z : ℕ) (hz : n < z) : P a z ↔ P a (n + 1) := by
      have ht := supp (swap z (n + 1)) (fun i hi =>
        swap_apply_of_ne_of_ne (by unfold n at *; omega) (by unfold n at *; omega))
        a z (by unfold n at *; omega)
      rw [swap_apply_left, swap_apply_of_ne_of_ne
        (show a ≠ z by unfold n at *; omega) (by unfold n at *; omega)] at ht
      exact ht
    refine ⟨n, P a (n + 1), ?_⟩
    intro x y ne t hx
    rcases (large h x y (by unfold n at *; omega)).mp hx with rfl | rfl
    · exact tail y (by unfold n at *; omega)
    · exact (sym _ _ ne).trans (tail x (by unfold n at *; omega))
  · rintro p q hp P fixP ⟨n, he⟩
    obtain ⟨d, hd, hs⟩ := move a p q hp
    let z := a + b + c + n + d + 1
    have ha : a ≠ z := by unfold z; omega
    have hz : d ≠ z := by unfold z; omega
    have eq := fixP (swap a d) hs a z ha
    rw [swap_apply_left, swap_apply_of_ne_of_ne ha.symm hz.symm] at eq
    have co := (large h a z (by unfold z; omega)).mpr (Or.inl rfl)
    have bad := (he d z hz (by unfold z; omega)).mpr
      (eq.mp ((he a z ha (by unfold z; omega)).mp co))
    exact ((large h d z (by unfold z; omega)).mp bad).elim hd ha.symm
