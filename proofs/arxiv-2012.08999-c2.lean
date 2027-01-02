import OMAStatements.S_arxiv_2012_08999_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2012_08999_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999_c2.main := by
  intro C H _ _ _ _ cl c fund P χ S area v hp gb hv hz add hom lower covers
  have count : ∀ L : List C, (∀ σ ∈ L, c σ ≤ 1) → c L.sum ≤ (L.length:ℝ) := by
    intro L
    induction L with
    | nil => simp [hz]
    | cons a L ih =>
      intro h
      have hh := h a (by simp)
      have hL := ih (fun σ hσ => h σ (by simp [hσ]))
      rw [List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith [add a L.sum]
  have mainBound : v ≤ -2*χ := by
    by_contra! h
    have hg : 0 < v+2*χ := by linarith
    obtain ⟨d,hd⟩ := exists_nat_gt ((2:ℝ)/(v+2*χ))
    have hd' := (div_lt_iff₀ hg).mp hd
    have hd0 : 0 < (d:ℝ) := lt_trans (div_pos (by norm_num) hg) hd
    obtain ⟨L,E,hinc,he,hcost,hcl⟩ := covers d (by exact_mod_cast hd0)
    have hm : cl ((d:ℝ)⁻¹ • L.sum) = fund := by
      rw [cl.map_smul,hcl,← mul_smul,inv_mul_cancel₀ hd0.ne',one_smul]
    have ht := lower _ hm
    rw [hom _ (inv_pos.mpr hd0), ← div_eq_inv_mul] at ht
    have le := (le_div_iff₀ hd0).mp ht
    have ht' : 3 * (L.length : ℝ) = 2 * E := by exact_mod_cast hinc
    linarith [count L hcost]
  have hs : S ≤ 0 := by
    have hn : χ ≤ 0 := by linarith
    rw [gb]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
  refine ⟨mainBound,hs,?_⟩
  intro h
  linarith [mul_le_mul_of_nonneg_left mainBound hp.le]
