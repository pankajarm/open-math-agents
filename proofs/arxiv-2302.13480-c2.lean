import OMAStatements.S_arxiv_2302_13480_c2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2302_13480_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480_c2.main := by
  intro F K inst decr ringK m z W L sumW step
  have recurrence : ∀ n ≥ m, L (n+1) - (Fintype.card F : K) * z * L n = 0 := by
    intro n hn
    apply sub_eq_zero.mpr
    rw [sumW, sumW]
    let e : (F × (Fin n → F)) ≃ (Fin (n+1) → F) := Fin.consEquiv (fun _ => F)
    rw [← Equiv.sum_comp e (W (n+1)), Fintype.sum_prod_type]
    calc
      _ = ∑ _x : F, ∑ a : Fin n → F, z * W n a := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro a _
        exact step n hn x a
      _ = _ := by simp [← Finset.mul_sum, mul_assoc]
  refine ⟨recurrence, ?_⟩
  intro zero n hn
  cases n with
  | zero => omega
  | succ n => simpa [zero] using recurrence n (by omega)
