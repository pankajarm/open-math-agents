import OMAStatements.S_arxiv_1801_04214_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_arxiv_1801_04214_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04214_c2.main := by
  intro D T d orders m
  constructor
  · rintro ⟨B,hB⟩
    have finite : ∀ b : Nat, ∃ M : Nat, ∀ p ≤ b, T p^(m+1) ≤ M := by
      intro b
      induction b with
      | zero =>
        refine ⟨T 0^(m+1), ?_⟩
        intro p hp
        rw [show p = 0 by omega]
      | succ b ih =>
        obtain ⟨M,hM⟩ := ih
        refine ⟨M + T (b+1)^(m+1), ?_⟩
        intro p hp
        by_cases h : p ≤ b
        · exact Nat.le_trans (hM p h) (Nat.le_add_right _ _)
        · rw [show p = b+1 by omega]
          exact Nat.le_add_left _ _
    obtain ⟨M,hM⟩ := finite B
    refine ⟨M,?_⟩
    intro p hp
    have hi : M < D^M := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left d M)
    have bound : T p^(m+1) ≤ D^M := by
      by_cases h : p ≤ B
      · exact Nat.le_trans (hM p h) (Nat.le_of_lt hi)
      · rw [hB p hp (by omega),one_pow]
        omega
    exact Nat.le_trans bound (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos))
  · rintro ⟨C,hC⟩
    refine ⟨D^C,?_⟩
    intro p hp big
    obtain ⟨e,he⟩ := orders p hp
    cases e with
    | zero => exact he.trans (pow_zero _)
    | succ n =>
      have h : p ≤ T p := by
        rw [he, pow_succ]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hp.pos)
      have high := Nat.le_trans (Nat.pow_le_pow_left h (m+1)) (hC p hp)
      rw [pow_succ, Nat.mul_comm (p^m) p] at high
      exact False.elim ((Nat.not_le_of_lt big) (Nat.le_of_mul_le_mul_right high (Nat.pow_pos hp.pos)))
