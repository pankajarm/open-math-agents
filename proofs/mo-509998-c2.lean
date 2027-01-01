import OMAStatements.S_mo_509998_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_509998_c2

theorem OMA.solution : type_of% @OMA.S_mo_509998_c2.main := by
  intro W hw b m
  constructor
  · intro len pair
    have app (l : List ℕ) (n : ℕ) : chi (l ++ [n]) = chi l + (-1 : ℤ)^l.length * n := by
      induction l with
      | nil => simp [chi]
      | cons a l ih =>
        simp only [List.cons_append, chi, ih, List.length_cons, pow_succ]
        ring
    have rev (l : List ℕ) : chi l.reverse = -((-1 : ℤ)^l.length) * chi l := by
      induction l with
      | nil => simp [chi]
      | cons a l ih =>
        rw [List.reverse_cons, app, List.length_reverse, ih, List.length_cons, pow_succ, chi]
        ring
    have equal (w : W) : 2 * chi (b w) = m := by
      obtain ⟨k,hk⟩ := len w
      have h := pair w
      rw [rev, hk, pow_mul] at h
      norm_num at h
      linarith
    obtain ⟨w⟩ := hw
    exact ⟨equal, w, fun v => by linarith [equal w, equal v]⟩
  · intro f c hc hsum
    obtain ⟨w⟩ := hw
    have step (n : ℕ) : ∃ v, chi (b w) + n ≤ chi (b v) := by
      induction n with
      | zero => exact ⟨w, by simp⟩
      | succ n ih =>
        obtain ⟨v,hv⟩ := ih
        exact ⟨f v, by rw [hsum]; omega⟩
    constructor
    · intro B
      obtain ⟨v,hv⟩ := step (B - chi (b w) + 1).toNat
      exact ⟨v, by omega⟩
    · rintro ⟨v,h⟩
      linarith [h (f v), hsum v]
