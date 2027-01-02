import OMAStatements.S_mo_333068_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_mo_333068_c2

theorem OMA.solution : type_of% @OMA.S_mo_333068_c2.main := by
  intro K _ q hq h2 h d m
  have nz (i : ℕ) : factQ q i ≠ 0 := by
    induction i with
    | zero => exact one_ne_zero
    | succ i ih => exact mul_ne_zero (h i) ih
  have step (r : ℕ) :
      Q q (r+1) * Q q (d+r+1) + Q q (d+2*(r+1)+1) =
      Q q (r+2) * Q q (d+(r+1)+1) := by
    rw [show d+2*(r+1)+1 = d+r+r+3 by omega]
    simp only [Q,pow_add,pow_one]
    field_simp
    ring
  have one : Q q 1 = 1 := by
    simp only [Q, pow_one]
    exact div_self (mul_ne_zero hq h2)
  have s (k : ℕ) : sixjSq q d m k = 1 / (Q q (m+d+1) * Q q (m+1)) := by
    unfold sixjSq
    dsimp only
    have fac (a : ℕ) : factQ q (a+1) = Q q (a+1) * factQ q a := by rw [factQ]
    rw [fac (m+d), fac m]
    have ha := nz (m-k)
    have hb := nz (d+k)
    have hc := nz k
    have hd := nz (m+d+k+1)
    have he := nz m
    have hf := nz (m+d)
    have hg := h m
    have hh := h (m+d)
    field_simp
  have e (r : ℕ) : part q d m r =
      Q q (r+1) * Q q (d+r+1) / (Q q (m+d+1) * Q q (m+1)) := by
    induction r with
    | zero => simp [part,s,one,div_eq_mul_inv]
    | succ r ih =>
      unfold part at *
      rw [Finset.sum_range_succ,ih,s,← mul_div_assoc,mul_one,← add_div,step]
  refine ⟨fun r _ => e r, ?_, ?_⟩
  · intro r _
    rw [e,e]
    rw [show d + (r+1) + 1 = d+r+2 by omega]
    ring
  · rw [e, Nat.add_comm d m, mul_comm (Q q (m+1)), div_self (mul_ne_zero (h _) (h _))]
