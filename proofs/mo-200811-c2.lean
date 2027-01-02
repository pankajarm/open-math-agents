import OMAStatements.S_mo_200811_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_200811_c2

theorem OMA.solution : type_of% @OMA.S_mo_200811_c2.main := by
  intro Ω P N X R mono total newton laws
  have prob (n : Nat) (hn : 3*n ≤ N+1) : P (ok X n) = (5/6)^n := by
    induction n with
    | zero =>
      have eq : ok X 0 = (fun _ => True) := by
        funext ω
        simp [ok]
      rw [eq,total,pow_zero]
    | succ n ih =>
      obtain ⟨l,b,ind,split⟩ := laws n (by omega)
      rw [ind,b,l,ih (by omega)] at split
      rw [pow_succ]
      linarith
  rw [← prob ((N+1)/3) (by omega)]
  apply mono
  intro ω real j hj badj
  obtain ⟨⟨h,k⟩,pos⟩ := badj
  have lt := (mul_le_mul_of_nonneg_right h.le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left k (lt_of_le_of_lt (abs_nonneg _) h))
  rw [← sq, sq_abs, ← abs_mul, abs_of_pos pos] at lt
  exact (not_le_of_gt lt) (newton ω real (3*j) (by omega))
