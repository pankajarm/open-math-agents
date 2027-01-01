import OMAStatements.S_arxiv_2108_13413_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2108_13413_c2

private lemma geometric (a : ℂ) (n : ℕ) :
    (a - 1) * (∑ k ∈ Finset.range n, a ^ k) = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13413_c2.main := by
  intro r s z hr hz primitive d M hM
  have stab : euler M d = euler d d := by
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      rw [euler,Nat.div_eq_of_lt (show d < m+1 by omega)]
      simp [ih]
  let a := z ^ (shift r s + (d : ℤ))
  have eq : horizontal r s z M d =
      (∑ k ∈ Finset.range r, a ^ k) * euler d d / r := by
    unfold horizontal
    rw [← Finset.sum_mul,stab]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    simp only [a,zpow_add₀ hz,zpow_natCast,mul_pow]
  have root : a ^ r = 1 := by
    change (z ^ (shift r s + (d : ℤ))) ^ r = 1
    rw [← zpow_natCast, ← zpow_mul]
    exact (primitive _).mpr (dvd_mul_left _ _)
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  refine ⟨stab, ?_, ?_⟩
  · intro c hc
    have e : a = 1 := by
      apply (primitive _).mpr
      refine ⟨c,?_⟩
      unfold shift
      unfold vdim at hc
      linarith
    rw [eq,e]
    simp [rn]
  · intro h
    have ne : a ≠ 1 := by
      intro b
      obtain ⟨c,hc⟩ := (primitive (shift r s + (d : ℤ))).mp b
      apply h c
      unfold shift at hc
      unfold vdim
      linarith
    have v := geometric a r
    rw [root, sub_self] at v
    have t := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr ne)
    rw [eq,t,zero_mul,zero_div]
