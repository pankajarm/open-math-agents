import OMAStatements.S_mo_147366_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_147366_c2

private theorem formula (w θ : ℚ) (m : ℕ) :
    raw w θ m = (w*(1-w)-1/6)*(m:ℚ)^3 + (1/6 + θ^2-θ)*m := by
  let B := fun k : ℕ =>
    (k:ℚ)*((1-w)*m-θ)*(w*m-θ) +
      (2*θ-m)*k*((k:ℚ)-1)/2 + (k:ℚ)*((k:ℚ)-1)*(2*(k:ℚ)-1)/6
  have partialSum (n : ℕ) :
      (∑ j ∈ Finset.range n, ((1-w)*m-((j:ℚ)+θ)) * (w*m-((j:ℚ)+θ))) = B n := by
    induction n with
    | zero => simp [B]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [B,Nat.cast_add,Nat.cast_one]
      ring
  rw [raw,partialSum]
  dsimp only [B]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_147366_c2.main := by
  have ghost (w θ m) : bc w θ m = -2*(6*w^2-6*w+1)*vir m := by
    rw [bc,formula,formula,vir]
    norm_num
    ring
  have dims (D : ℕ) (θ : ℚ) :
      (cancels 0 D θ ↔ D=26) ∧ (cancels 1 D θ ↔ D=10) ∧
      (cancels 2 D θ ↔ D=4) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro h
      have e := h 2 (by decide)
      norm_num [anomaly,ghost,vir] at e
      exact_mod_cast (show (D:ℚ) = 26 by linarith)
    · rintro rfl m _
      norm_num [anomaly,ghost]
    · intro h
      have e := h 2 (by decide)
      norm_num [anomaly,ghost,vir] at e
      exact_mod_cast (show (D:ℚ) = 10 by linarith)
    · rintro rfl m _
      norm_num [anomaly,ghost]
      ring
    · intro h
      have e := h 2 (by decide)
      norm_num [anomaly,ghost,vir] at e
      exact_mod_cast (show (D:ℚ) = 4 by linarith)
    · rintro rfl m _
      norm_num [anomaly,ghost]
      ring
  refine ⟨ghost,dims,?_⟩
  intro c h
  have hc : c=3 := sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  subst c
  refine ⟨?_,by norm_num,?_⟩
  · intro x hx eq
    have := (eq_div_iff hx).mp eq
    linarith
  intro θ h
  have := (dims 2 θ).2.2.mp h
  omega
