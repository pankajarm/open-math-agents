import OMAStatements.S_arxiv_2307_03144_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2307_03144_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03144_c2.main := by
  intro H hH
  have kernel (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/3) : |K H u| ≤ 11*u^4 := by
    unfold K
    rw [abs_div,abs_of_pos (show 0 < u^3 by positivity),div_le_iff₀ (by positivity)]
    have coeff : 0 ≤ 5-3*u^2 := by nlinarith
    have top := mul_le_mul_of_nonneg_left (abs_le.mp (hH u hu hu')).2 coeff
    have bot := mul_le_mul_of_nonneg_left (abs_le.mp (hH u hu hu')).1 coeff
    have h7 : 0 < u^7 := by positivity
    have h9 : 0 < u^9 := by positivity
    exact abs_le.mpr ⟨by linarith only [top,h7,h9],by linarith only [bot,h7,h9]⟩
  refine ⟨kernel,?_⟩
  intro n M L hn hM
  have nh : (0:ℝ) < n := by exact_mod_cast hn
  have taule (m : ℕ) : (tau m : ℝ) ≤ m := by
    exact_mod_cast (show tau m ≤ m by
      unfold tau
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_range m))
  have step (m : ℕ) (hm : n ≤ m) :
      |tailTerm H n m| ≤ 4*(n:ℝ)^4/m - 4*(n:ℝ)^4/((m+1 : ℕ):ℝ) := by
    have mn : (n:ℝ) ≤ m := by exact_mod_cast hm
    have mh := nh.trans_le mn
    have mo : (1:ℝ) ≤ m := by exact_mod_cast hn.trans_le hm
    have small : (n:ℝ)/(2*m+n) ≤ 1/3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have upper : (n:ℝ)/(2*m+n) ≤ n/(2*(m:ℝ)) :=
      div_le_div_of_nonneg_left nh.le (by positivity) (by linarith)
    have t : (tau (m+n) : ℝ) ≤ 2*m := by
      have l := taule (m+n)
      push_cast at l
      linarith
    unfold tailTerm
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (tau m : ℝ) * tau (m+n) by positivity)]
    calc
      _ ≤ ((m:ℝ)*(2*m)) * (11*((n:ℝ)/(2*m))^4) := by
        apply mul_le_mul (mul_le_mul (taule m) t (by positivity) mh.le) _ (abs_nonneg _) (by positivity)
        exact (kernel _ (by positivity) small).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper 4) (by norm_num))
      _ = 11*(n:ℝ)^4/(8*m^2) := by field_simp; ring
      _ ≤ _ := by
        push_cast
        have h := mul_le_mul_of_nonneg_left mo (show 0 ≤ (n:ℝ)^4 by positivity)
        field_simp
        linarith [show (0:ℝ) ≤ (n:ℝ)^4 by positivity]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    linarith [step (M+L) (by omega)]
