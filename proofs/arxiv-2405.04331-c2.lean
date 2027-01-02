import OMAStatements.S_arxiv_2405_04331_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2405_04331_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331_c2.main := by
  intro t ht ht2
  have hdet : 0 < covol t := by unfold covol; linarith
  refine ⟨hdet, ?_, ?_⟩
  · rw [lt_div_iff₀ hdet]
    unfold area covol
    have hi : t ≤ 99/70 := by nlinarith
    have hprod := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hi)
    linarith
  intro m n h
  dsimp only
  by_cases hz : n = 0
  · subst n
    left
    have hm : (2:ℤ) ≤ |2*m+0| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast hm
  right
  have eq : |(2*t-1)*(n:ℝ)| = (2*t-1)*|(n:ℝ)| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*t-1)]
  rw [eq]
  by_cases hn : 2 ≤ |n|
  · left
    have hn' : (2:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hn
    nlinarith
  right
  rw [abs_eq_max_neg] at hn
  have hx : (1:ℤ) ≤ |2*m+n| := by rw [abs_eq_max_neg]; omega
  have hy : |n| = 1 := by rw [abs_eq_max_neg]; omega
  have h1 : (1:ℝ) ≤ |2*(m:ℝ)+n| := by exact_mod_cast hx
  have h2 : |(n:ℝ)| = 1 := by exact_mod_cast hy
  rw [h2]
  linarith
