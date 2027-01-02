import OMAStatements.S_arxiv_2310_17756_c2
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2310_17756_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756_c2.main := by
  intro R _ t
  have expand (p : ℕ → R) (n : ℕ) :
      forests t p (n+1) = ∑ k : Fin (n+1),
        (n.descFactorial k.val : R) * (t^k.val * p (k.val+1) * forests t p (n-k.val)) := by
    rw [forests]
    simp [Finset.sum_const, nsmul_eq_mul]
  constructor
  · intro p c c0 recC n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [forests,c0]
      | succ n =>
        rw [expand,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
            mul_comm ((n : R)+1),mul_assoc,recC,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
        have hh : ((n-k.val).factorial : R) * (n.descFactorial k.val : R) =
            (n.factorial : R) := by
          rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial hk]
        rw [ih _ (by omega), ← hh]
        ring
  · intro y
    let p : ℕ → R := fun _ => y
    have step (n : ℕ) : forests t p (n+1) = (y + (n : R) * t) * forests t p n := by
      cases n with
      | zero => simp [expand,p]
      | succ n =>
        rw [expand,Fin.sum_univ_succ,add_mul]
        apply congrArg₂ (· + ·)
        · simp [p]
        · rw [expand p n,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          simp only [Fin.val_succ,Nat.succ_descFactorial_succ,Nat.cast_mul,
            Nat.succ_sub_succ_eq_sub,pow_succ,p]
          ring
    intro n
    change forests t p n = _
    induction n with
    | zero => simp [forests]
    | succ n ih =>
      rw [step,Finset.prod_range_succ,ih,mul_comm]
