import OMAStatements.S_mo_378802_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_378802_c2

namespace GregoryColumn

private lemma point (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ w n x ∧ x * (1-x) ≤ ((n : ℝ)+1) * w n x := by
  induction n with
  | zero =>
    simp only [w, Nat.cast_zero, zero_add, one_mul]
    exact ⟨mul_nonneg hx (sub_nonneg.mpr hy), le_rfl⟩
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : (0 : ℝ) < n + 2 := by linarith
    rw [w, Nat.cast_succ, show (n : ℝ) + 1 + 1 = n + 2 by ring]
    constructor
    · exact div_nonneg (mul_nonneg ih.1 (by linarith)) hp.le
    · rw [mul_div_cancel₀ _ hp.ne']
      exact ih.2.trans (by nlinarith [mul_nonneg ih.1 (sub_nonneg.mpr hy)])

private lemma meshBound (n N : ℕ) (hN : 0 < N) :
    1 ≤ 8 * ((n : ℝ)+1) * mesh n N := by
  have hP : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : (0 : ℝ) < 2 * N := by linarith
  let a (i : ℕ) := let x := (i : ℝ) / (2 * (N : ℝ))
                   w n x + w n (x + 1/2)
  have bound (m : ℕ) (hm : m ≤ N) :
      (m : ℝ) ≤ 4 * ((n : ℝ)+1) * total a m := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have le : m ≤ N := Nat.le_of_succ_le hm
      let x := (m : ℝ) / (2 * (N : ℝ))
      have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hp.le
      have hy : x ≤ 1/2 := by
        apply (div_le_iff₀ hp).mpr
        linarith [show (m : ℝ) ≤ N from Nat.cast_le.mpr le]
      have pair : 1 ≤ 4 * ((n : ℝ)+1) * a m := by
        change 1 ≤ 4 * ((n : ℝ)+1) * (w n x + w n (x+1/2))
        nlinarith [(point n x hx (by linarith)).2,
          (point n (x+1/2) (by linarith) (by linarith)).2,
          mul_nonneg hx (sub_nonneg.mpr hy)]
      rw [total, Nat.cast_succ, mul_add _ (total a m)]
      exact add_le_add (ih le) pair
  change 1 ≤ 8 * ((n : ℝ)+1) * (total a N / (2 * (N : ℝ)))
  rw [← mul_div_assoc, le_div_iff₀ hp]
  linarith [bound N le_rfl]

private lemma block (a : ℕ → ℝ) (ha : ∀ n : ℕ, 1 ≤ 8 * ((n : ℝ)+1) * a n)
    (n : ℕ) : 1 ≤ 16 * (total a (n + (n+1)) - total a n) := by
  have bound (m : ℕ) (hm : m ≤ n+1) :
      (m : ℝ) ≤ ((n : ℝ)+1) * (16 * (total a (n + m) - total a n)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have lo := ha (n+m)
      rw [Nat.cast_add] at lo
      have hnm : (m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_succ_le_succ hm)
      have hn := Nat.cast_nonneg (α := ℝ) n
      have hm' := Nat.cast_nonneg (α := ℝ) m
      have pos : 0 ≤ a (n+m) := by
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ 8 * ((n : ℝ)+m+1) by linarith) h.le
        linarith
      change ((m+1 : ℕ) : ℝ) ≤ ((n : ℝ)+1) * (16 * (total a (n+m) + a (n+m) - total a n))
      rw [Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hm), mul_le_mul_of_nonneg_right hnm pos]
  have h := bound (n+1) le_rfl
  rw [Nat.cast_succ] at h
  have hp : 0 < (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) hp

end GregoryColumn

open GregoryColumn

theorem OMA.solution : type_of% @OMA.S_mo_378802_c2.main := by
  intro G hG
  have ha (n : ℕ) : 1 ≤ 8 * ((n : ℝ)+1) * column G n := by
    have hp : 0 < 8 * ((n : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    by_contra! bad
    have h := lt_div_iff₀' hp |>.mpr bad
    obtain ⟨M,hM⟩ := hG n _ (sub_pos.mpr h)
    have hr := (abs_lt.mp (hM (M+1) (Nat.le_succ M))).2
    have hl := (div_le_iff₀' hp).mpr (meshBound n (M+1) (Nat.succ_pos _))
    linarith
  refine ⟨ha, ?_⟩
  intro k
  induction k with
  | zero => exact ⟨0,by simp [total]⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨N+(N+1),?_⟩
    rw [Nat.cast_succ]
    linarith [block (column G) ha N]
