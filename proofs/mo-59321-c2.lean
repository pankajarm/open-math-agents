import OMAStatements.S_mo_59321_c2
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_59321_c2

variable {R : Type} [CommRing R]

private lemma rowZero (q : R) : rowCoeff q 0 = 1 := by
  simp [rowCoeff]

private lemma stageCorrect (q : R) (m : ℕ) :
    ∀ k, k ≤ m → stage q m k = rowCoeff q k := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp [stage, rowZero]
  | succ m ih =>
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have h0 : stage q m 0 = 1 := (ih 0 (Nat.zero_le _)).trans (rowZero q)
      rw [stage, timesFactor, if_pos (Nat.le_refl _), Nat.sub_self, h0, mul_one,
        add_comm, sub_add_cancel]
    · rw [stage, timesFactor, if_neg (Nat.not_le.mpr hlt), add_zero]
      exact ih _ (Nat.le_of_lt_succ hlt)

theorem OMA.solution : type_of% @OMA.S_mo_59321_c2.main := by
  intro R _ q c
  constructor
  · intro h
    have recover (n : ℕ) (e : productTo c n = stage q n) : c n = factors q n := by
      have hn := h (n+1) (n+1) (Nat.le_refl _)
      have h0 : productTo c n 0 = 1 := (h n 0 (Nat.zero_le _)).trans (rowZero q)
      rw [productTo, timesFactor, if_pos (Nat.le_refl _), Nat.sub_self, h0, mul_one, e] at hn
      rw [factors, ← hn, add_comm, add_sub_cancel_right]
    have same (n : ℕ) : productTo c n = stage q n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [productTo, ih, recover n ih]
        rfl
    exact funext fun n => recover n (same n)
  · rintro rfl
    have e (n : ℕ) : productTo (factors q) n = stage q n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [productTo, ih]
        rfl
    intro n k hk
    rw [e n]
    exact stageCorrect q n k hk
