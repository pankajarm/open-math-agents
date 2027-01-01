import OMAStatements.S_mo_354390_c2
import Mathlib

open Matrix OMA.S_mo_354390_c2

namespace FloorRec

/-- The power-sum sequence `s_n`. -/
def s (p q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => p
  | (n + 2) => p * s p q (n + 1) + q * s p q n

theorem mat (p q : ℤ) (n : ℕ) : M p q ^ n *ᵥ ![p, 2] = ![s p q (n + 1), s p q n] := by
  induction n with
  | zero => ext i; fin_cases i <;> simp [s]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i; fin_cases i <;> simp [M, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sum_pow (p q : ℤ) (C β : ℝ) (h1 : C + β = p) (h2 : C * β = -q) :
    ∀ n, (s p q n : ℝ) = C ^ n + β ^ n
  | 0 => by simp [s]; norm_num
  | 1 => by simp [s, h1]
  | (n + 2) => by
    have e1 := sum_pow p q C β h1 h2 (n + 1)
    have e0 := sum_pow p q C β h1 h2 n
    simp only [s]
    push_cast
    rw [e1, e0, ← h1, show (q : ℝ) = -(C * β) by rw [h2]; ring]
    ring

end FloorRec

theorem OMA.solution : type_of% @OMA.S_mo_354390_c2.main := by
  intro p q C β h1 h2 hb n
  rw [FloorRec.mat]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hs := FloorRec.sum_pow p q C β h1 h2 n
  have hC : C ^ n = (FloorRec.s p q n : ℝ) - β ^ n := by rw [hs]; ring
  have hle : |β ^ n| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb.le
  rw [hC, Int.floor_eq_iff]
  split_ifs with h
  · push_cast
    have : β ^ n ≤ 1 := (le_abs_self _).trans hle
    constructor <;> linarith
  · push Not at h
    have hne : β ^ n ≠ -1 := by
      intro he
      have : |β| ^ n = 1 := by rw [← abs_pow, he]; norm_num
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; norm_num at he
      · have := pow_lt_one₀ (abs_nonneg β) hb h0.ne'
        linarith
    have : -1 ≤ β ^ n := (neg_le_of_abs_le hle)
    push_cast
    constructor <;> [linarith; (have := lt_of_le_of_ne this (Ne.symm hne); linarith)]
