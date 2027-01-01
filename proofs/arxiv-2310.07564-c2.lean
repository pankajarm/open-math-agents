import OMAStatements.S_arxiv_2310_07564_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_arxiv_2310_07564_c2

private theorem delta {I : Type} [Fintype I] [DecidableEq I]
    (i₀ : I) {m : ℝ} (hm : 1 ≤ m) (hi : (Fintype.card I : ℝ) = m) :
    (∑ i : I, |(if i=i₀ then (1:ℝ) else 0) - 1/m|) = 2*(1-1/m) := by
  have hp : 0 < m := by linarith
  have aux : ∀ i : I, |(if i=i₀ then (1:ℝ) else 0) - 1/m| =
      (if i=i₀ then 1-2/m else 0) + 1/m := by
    intro i
    by_cases e : i=i₀
    · have h : 1/m ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      rw [if_pos e, if_pos e, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [if_neg e, if_neg e, zero_sub, abs_neg, abs_of_pos (by positivity), zero_add]
  simp only [aux, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hi]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_07564_c2.main := by
  intro I J _ _ _ _ D hd hi hj i₀ z q hq0 hqs
  have hD : 0 < D := by linarith
  have hB : 0 < D-1 := by linarith
  have pp : ∀ n j, plus D z n j - 1/(D-1) =
      (1/D)^n * ((if j=z then 1 else 0) - 1/(D-1)) := by
    intro n j
    induction n with
    | zero => simp [plus]
    | succ n ih =>
      rw [plus, pow_succ, mul_right_comm, ← ih]
      field_simp
      ring
  have qq : ∀ n i, (∑ j, q n i j) - 1/D =
      (1/2)^n * ((if i=i₀ then 1 else 0) - 1/D) := by
    intro n i
    induction n with
    | zero => simp [hq0]
    | succ n ih =>
      rw [hqs, pow_succ, mul_right_comm, ← ih]
      ring
  have pe : ∀ n, distance D (fun _ : I => fun j => plus D z n j / D) =
      (1/D)^n * (2*(1-1/(D-1))) := by
    intro n
    unfold distance
    simp only [← sub_div, pp, abs_div, abs_mul, abs_of_pos hD,
      abs_of_pos (show 0 < (1/D)^n by positivity), ← Finset.sum_div,
      ← Finset.mul_sum, delta z (by linarith) hj, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul,hi]
    field_simp
  have qe : ∀ n, (1/2)^n * (2*(1-1/D)) ≤ distance D (q n) := by
    intro n
    rw [← delta i₀ (by linarith) hi, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have eq : ∑ j, (q n i j - (1/(D-1))/D) =
        (1/2)^n * ((if i=i₀ then 1 else 0) - 1/D) := by
      rw [← qq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hj]
      field_simp
    have aux := Finset.abs_sum_le_sum_abs (fun j => q n i j - (1/(D-1))/D) Finset.univ
    rw [eq,abs_mul,abs_of_pos (show 0 < ((1:ℝ)/2)^n by positivity)] at aux
    exact aux
  have base : (1/D) * (2*(1-1/(D-1))) ≤ (1/2)^2 * (2*(1-1/D)) := by
    field_simp
    nlinarith [sq_nonneg (D-3)]
  intro n
  rw [pe,pow_succ,mul_assoc]
  apply le_trans _ (qe (n+2))
  rw [pow_add, mul_assoc]
  have hh : (1:ℝ)/D ≤ 1/2 := by field_simp; linarith
  have hnn : 0 ≤ 1-1/(D-1) := sub_nonneg.mpr ((div_le_iff₀ hB).mpr (by linarith))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hh n) base
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hnn)) (by positivity)
