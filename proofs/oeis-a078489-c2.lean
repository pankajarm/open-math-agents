import OMAStatements.S_oeis_a078489_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a078489_c2

private lemma rows (B : Nat) :
    ∃ s k : Nat, 0 < s ∧ B < s+k+1 ∧ (s+k+1)*s = (k+2)*(k+1) := by
  induction B with
  | zero => exact ⟨1,0,by decide⟩
  | succ B ih =>
    obtain ⟨s,k,hs,hb,eq⟩ := ih
    refine ⟨2*s+3*k+4,3*s+5*k+5,by omega,by omega,?_⟩
    nlinarith

private lemma ratio (t k : Nat) :
    (t+1).choose (k+2) * ((k+2)*(k+1)) =
      t.choose k * ((t+1)*(t-k)) := by
  rw [← Nat.mul_assoc, ← Nat.add_one_mul_choose_eq t (k+1),
    Nat.mul_assoc, Nat.choose_succ_right_eq]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a078489_c2.main := by
  intro B
  obtain ⟨s,k,hs,hb,eq⟩ := rows B
  refine ⟨s+k+1,k+2,hb,by omega,by omega,?_,?_⟩
  · change (s+k+1).choose (k+2) = (s+k).choose k
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (k+2)*(k+1) from Nat.mul_pos (by omega) (by omega))
    rw [ratio, Nat.add_sub_cancel, eq]
  · intro i lo hi
    obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_comm] at er
    subst i
    change (s+k).choose r < (s+k+1).choose (r+2)
    have inc : (r+2)*(r+1) < (k+2)*(k+1) := by
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : r+2 < k+2)
        (by omega : 0 < r+1))
      exact Nat.mul_le_mul_left _ (by omega)
    have bound : (r+2)*(r+1) < (s+k+1)*(s+k-r) := by
      rw [← eq] at inc
      exact Nat.lt_of_lt_of_le inc (Nat.mul_le_mul_left _ (by omega))
    apply Nat.lt_of_mul_lt_mul_right (a := (r+2)*(r+1))
    rw [ratio]
    exact Nat.mul_lt_mul_of_pos_left bound (Nat.choose_pos (by omega))
