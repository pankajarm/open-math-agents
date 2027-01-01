import OMAStatements.S_oeis_a070973_c2
import Mathlib.Init

open OMA.S_oeis_a070973_c2

private theorem gain (k : Nat) (h : 2 ≤ term k) : term k < term (k+1) := by
  have hdiv : term k * 2^k ≤ 3^k := Nat.div_mul_le_self _ _
  change term k + 1 ≤ 3^(k+1) / 2^(k+1)
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    (term k+1) * (2^k*2) = ((term k+1)*2) * 2^k := by
      rw [Nat.mul_comm (2^k),Nat.mul_assoc]
    _ ≤ (term k*3) * 2^k := Nat.mul_le_mul_right _ (by omega)
    _ = (term k * 2^k)*3 := Nat.mul_right_comm _ _ _
    _ ≤ 3^k * 3 := Nat.mul_le_mul_right _ hdiv

private theorem grow (k : Nat) (hk : 0 < k) : k ≤ term k ∧ term k < term (k+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      decide
    obtain ⟨ha,hb⟩ := ih (by omega)
    exact ⟨by omega,gain _ (by omega)⟩

private theorem strict (i k : Nat) (hi : 0 < i) (h : i < k) : term i < term k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have g := (grow k (by omega)).2
    by_cases he : i = k
    · rw [he]
      exact g
    · exact Nat.lt_trans (ih (by omega)) g

theorem OMA.solution : type_of% @OMA.S_oeis_a070973_c2.main := by
  intro k hk
  have ht : 0 < term k := Nat.lt_of_lt_of_le hk (grow k hk).1
  refine ⟨⟨ht,hk,Nat.dvd_refl _,?_⟩,?_,?_⟩
  · intro i hi hik hd
    have hu := Nat.le_of_dvd (Nat.lt_of_lt_of_le hi (grow i hi).1) hd
    exact Nat.not_le_of_gt (strict i k hi hik) hu
  · intro x hx
    exact Nat.le_of_dvd ht hx.2.2.1
  · unfold term
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
