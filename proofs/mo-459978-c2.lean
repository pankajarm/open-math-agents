import OMAStatements.S_mo_459978_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic

open OMA.S_mo_459978_c2

theorem OMA.solution : type_of% @OMA.S_mo_459978_c2.main := by
  intro k X Y fk ax mx ay my N hN q n f hq hf F i G e he hi hG hWeight
  intro a x hx hFx
  have powers (m : ℕ) : (F^[m]) x = a^m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hFx, smul_smul, pow_succ]
  have hne : e x ≠ 0 := by
    intro h
    apply hx
    apply he
    rw [h, map_zero]
  have eig : G (e x) = a ^ f • e x := by
    rw [hG, hi, powers, map_smul]
  have weighted := hWeight _ _ hne eig
  have eq : (N a)^f = (q^n)^f := by
    calc
      (N a)^f = N (a^f) := (map_pow N a f).symm
      _ = (q^f)^n := weighted
      _ = q^(f*n) := (pow_mul q f n).symm
      _ = q^(n*f) := by rw [Nat.mul_comm f n]
      _ = (q^n)^f := pow_mul q n f
  exact (pow_left_inj₀ (hN a) (pow_nonneg hq.le n) (Nat.ne_of_gt hf)).mp eq
