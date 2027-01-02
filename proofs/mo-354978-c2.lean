import OMAStatements.S_mo_354978_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_354978_c2

set_option maxHeartbeats 1300000 in
theorem OMA.solution : type_of% @OMA.S_mo_354978_c2.main := by
  intro μ mass hm hc mono
  have one (n : ℕ) : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
  have pos (n : ℕ) : (0:ℝ) < 4^n := by linarith [one n]
  have low (n : ℕ) : 1 / ((17/4 : ℝ) * 4^n)^2 * mass n ≤ μ n kernel := by
    rw [← hc]
    apply mono
    intro t h h'
    unfold kernel
    apply one_div_le_one_div_of_le
    · exact pow_pos (by nlinarith) _
    · have hl : t^2+1/4 ≤ (17/4:ℝ)*4^n := by
        rw [pow_succ (4:ℝ) n] at h'
        linarith [one n]
      exact pow_le_pow_left₀ (by nlinarith) hl _
  have nonneg (n : ℕ) : 0 ≤ μ n kernel :=
    le_trans (mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (hm n)) (low n)
  constructor
  · intro A ha hb
    have high (n : ℕ) : μ n kernel ≤ A / 4^n := by
      have he : μ n kernel ≤ μ n (fun _ => 1 / ((4:ℝ)^n)^2) := by
        apply mono
        intro t h _
        apply one_div_le_one_div_of_le (pow_pos (pos n) _)
        apply pow_le_pow_left₀ (pos n).le
        linarith
      rw [hc] at he
      apply he.trans
      have he' := mul_le_mul_of_nonneg_left (hb n) (show 0 ≤ 1 / ((4:ℝ)^n)^2 by
        exact div_nonneg zero_le_one (sq_nonneg _))
      apply he'.trans
      have := (pos n).ne'
      field_simp
      <;> linarith
    have nn (n k : ℕ) : 0 ≤ block μ n k := by
      induction k generalizing n with
      | zero => simp [block]
      | succ k ih => rw [block]; exact add_nonneg (nonneg n) (ih _)
    have bd (n k : ℕ) : block μ n k ≤ (4*A/3) / 4^n := by
      induction k generalizing n with
      | zero => rw [block]; exact div_nonneg (by linarith) (pos n).le
      | succ k ih =>
        rw [block]
        apply (add_le_add (high n) (ih _)).trans
        rw [pow_succ]
        have := (pos n).ne'
        apply le_of_eq
        field_simp
        <;> ring
    have splitBlock (n k j : ℕ) :
        block μ n (k+j) = block μ n k + block μ (n+k) j := by
      induction k generalizing n with
      | zero => simp [block]
      | succ k ih =>
        rw [Nat.succ_add,block,block,ih]
        rw [show n+1+k=n+k.succ by omega,add_assoc]
    intro n
    let S : Set ℝ := Set.range (block μ n)
    have hs : S.Nonempty := ⟨_,0,rfl⟩
    have bds : BddAbove S := by
      refine ⟨4*A/3 / 4^n,?_⟩
      rintro _ ⟨k,rfl⟩
      exact bd _ _
    have lub : IsLUB S (sSup S) := isLUB_csSup hs bds
    have le (k : ℕ) : block μ n k ≤ sSup S := lub.1 ⟨k,rfl⟩
    refine ⟨sSup S,lub,(nn n 0).trans (le 0),?_,?_⟩
    · apply lub.2
      rintro _ ⟨k,rfl⟩
      exact bd _ _
    · intro k
      refine ⟨sub_nonneg.mpr (le k),?_⟩
      apply sub_le_iff_le_add.mpr
      apply lub.2
      rintro _ ⟨j,rfl⟩
      rcases le_total k j with h | h
      · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [splitBlock,add_comm]
        exact add_le_add_left (bd _ _) _
      · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
        rw [splitBlock]
        linarith [nn (n+j) l,nn (n+(j+l)) 0,bd (n+(j+l)) 0]
  · intro C bound n
    have hh := (low n).trans (show μ n kernel ≤ C / 4^n by
      simpa [block] using bound n 1)
    have := pos n
    field_simp at hh ⊢
    <;> linarith
