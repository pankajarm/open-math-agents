import OMAStatements.S_oeis_a218976_c2
import Mathlib.Init

open OMA.S_oeis_a218976_c2

private theorem grows (a b : Nat) (h : a ≤ b) : fact a ∣ fact b := by
  induction b with
  | zero =>
    rw [show a = 0 by omega]
    exact Nat.dvd_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
      exact Nat.dvd_refl _
    · rw [fact]
      exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem blocks (n : Nat) : 10^n ∣ fact (5*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2 ∣ (5*n+1)*(5*n+2) := by
      by_cases he : 2 ∣ 5*n+1
      · exact Nat.dvd_mul_right_of_dvd he _
      · exact Nat.dvd_mul_left_of_dvd (by omega) _
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := ih
    refine ⟨(n+1)*(5*n+4)*(5*n+3)*t*u,?_⟩
    rw [Nat.mul_succ, Nat.pow_succ]
    simp only [fact]
    rw [hu]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a218976_c2.main := by
  constructor
  · refine ⟨by decide,?_⟩
    intro k hk
    exact Nat.dvd_trans (blocks _) (grows _ _ (by omega))
  · rintro d ⟨hd,h⟩
    by_cases h₁ : 6 ≤ d
    · exact h₁
    have h₂ : 1 ≤ 5/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have h₃ : 10^3 ∣ fact 14 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 10 (show 3 ≤ 2+5/d by omega)) (h 5 (by decide))
    exact False.elim ((by decide : ¬10^3 ∣ fact 14) h₃)
