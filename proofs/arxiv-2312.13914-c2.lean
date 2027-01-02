import OMAStatements.S_arxiv_2312_13914_c2
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2312_13914_c2

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914_c2.main := by
  intro B hB
  have inBox (n : ℕ) (x : ℤ) : x ∈ box n ↔ x.natAbs ≤ n := by
    rw [box,Finset.mem_Icc]
    omega
  constructor
  · intro x y
    rw [points,Finset.mem_sigma,inBox,inBox]
    change x.natAbs ≤ B ∧ y.natAbs ≤ B / max 1 x.natAbs ↔
      max 1 x.natAbs * max 1 y.natAbs ≤ B
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm y.natAbs]
    by_cases hy : y.natAbs = 0
    · rw [hy, Nat.mul_zero, max_eq_left (by omega : 0 ≤ (1:ℕ)), Nat.mul_one]
      omega
    · rw [max_eq_right (show 1 ≤ y.natAbs by omega)]
      have hh := Nat.le_mul_of_pos_right (max 1 x.natAbs) (show 0 < y.natAbs by omega)
      omega
  have cardBox (n : ℕ) : (box n).card = 2*n + 1 := by
    rw [box,Int.card_Icc]
    omega
  have signedSum (f : ℕ → ℕ) (n : ℕ) :
      ∑ x ∈ box n, f x.natAbs =
        f 0 + 2 * ∑ i ∈ Finset.range n, f (i+1) := by
    induction n with
    | zero => simp [box]
    | succ n ih =>
      have hbox : box (n+1) = insert (-(↑(n+1 : ℕ) : ℤ))
          (insert (↑(n+1 : ℕ) : ℤ) (box n)) := by
        ext x
        simp only [box,Finset.mem_insert,Finset.mem_Icc]
        omega
      rw [hbox,Finset.sum_insert (by simp [inBox]; omega),
          Finset.sum_insert (by simp [inBox]; omega),ih,Finset.sum_range_succ]
      simp only [Int.natAbs_neg,Int.natAbs_natCast]
      omega
  have count : (points B).card =
      4 * (∑ i ∈ Finset.range B, B / (i+1)) + 4*B + 1 := by
    rw [points,Finset.card_sigma]
    simp only [cardBox]
    rw [signedSum (fun m => 2 * (B / max 1 m) + 1)]
    simp [Finset.sum_add_distrib,← Finset.mul_sum]
    omega
  refine ⟨count,?_⟩
  intro L h1 step
  have hBr : 0 ≤ (B:ℝ) := Nat.cast_nonneg B
  have low (i : ℕ) (hi : 1 ≤ i) :
      (B:ℝ) * (L (i+1)-L i) ≤ ((B / i : ℕ) : ℝ) + 1 := by
    have hp : 0 < (i:ℝ) := by exact_mod_cast hi
    have lt : B < (B / i + 1) * i := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (B / i)]
      have h0 := Nat.mod_lt B hi
      have h2 := Nat.div_add_mod B i
      omega
    have lt' : (B:ℝ) < (((B / i : ℕ):ℝ) + 1) * i := by exact_mod_cast lt
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step i hi).1 hBr).trans (by simpa using lt'.le)
  have high (i : ℕ) (hi : 1 ≤ i) :
      ((B / (i+1) : ℕ):ℝ) ≤ (B:ℝ) * (L (i+1)-L i) := by
    have hp : 0 < (i:ℝ)+1 := by exact_mod_cast (Nat.succ_pos i)
    have hl : ((B / (i+1) : ℕ):ℝ) * ((i:ℝ)+1) ≤ (B:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self B (i+1)
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact hl.trans (by simpa using mul_le_mul_of_nonneg_left (step i hi).2 hBr)
  let S (k : ℕ) := ∑ i ∈ Finset.range k, ((B / (i+1) : ℕ) : ℝ)
  have lower (k : ℕ) : (B:ℝ) * L (k+1) ≤ S k + k := by
    induction k with
    | zero => simp [S,h1]
    | succ k ih =>
      have hh := low (k+1) (by omega)
      have hs : S (k+1) = S k + ((B / (k+1) : ℕ):ℝ) := Finset.sum_range_succ _ _
      rw [hs,Nat.cast_succ]
      linarith
  have upper (k : ℕ) : S (k+1) ≤ (B:ℝ) * L (k+1) + B := by
    induction k with
    | zero => simp [S,h1]
    | succ k ih =>
      have hh := high (k+1) (by omega)
      have hs : S (k+1+1) = S (k+1) + ((B / (k+1+1) : ℕ):ℝ) :=
        Finset.sum_range_succ _ _
      rw [hs]
      linarith
  have hlow : (B:ℝ) * L B ≤ S B + B := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show B ≠ 0 by omega)
    change B = k + 1 at hk
    have hh := lower k
    have hs : S B = S k + ((B / (k+1) : ℕ):ℝ) := by
      conv => lhs; rw [hk]
      exact Finset.sum_range_succ _ _
    have ht : (k:ℝ) ≤ B := by exact_mod_cast (show k ≤ B by omega)
    have hn := Nat.cast_nonneg (α:=ℝ) (B / (k+1))
    rw [← hk] at hh
    linarith
  have hupp : S B ≤ (B:ℝ) * L B + B := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show B ≠ 0 by omega)
    change B = k + 1 at hk
    have hh := upper k
    rwa [← hk] at hh
  rw [count]
  push_cast
  dsimp only [S] at hlow hupp
  constructor <;> linarith
