import OMAStatements.S_arxiv_1905_02364_c2
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02364_c2.main := by
  intro f hf hn p hp r _ hsplit
  have : Fact p.Prime := ⟨hp⟩
  set g := f.map (Int.castRingHom (ZMod p)) with hg
  have hgdeg : g.natDegree = f.natDegree := hf.natDegree_map _
  have hcoef : g.coeff (f.natDegree - 1) = ((f.coeff (f.natDegree - 1) : ℤ) : ZMod p) := by
    rw [hg, coeff_map]; simp
  have hnext : g.nextCoeff = g.coeff (f.natDegree - 1) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hgdeg]
  have hsum : ((f.coeff (f.natDegree - 1) : ℤ) : ZMod p) = -∑ i, ((r i : ℕ) : ZMod p) := by
    rw [← hcoef, ← hnext, hsplit, prod_X_sub_C_nextCoeff]
  have hd1 : (p : ℤ) ∣ (∑ i, (r i : ℤ)) + f.coeff (f.natDegree - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hsum]; ring
  refine ⟨hd1, ?_, ?_⟩
  · have h0 : g.coeff 0 = ((f.coeff 0 : ℤ) : ZMod p) := by
      rw [hg, coeff_map]; simp
    have h0' : ((f.coeff 0 : ℤ) : ZMod p) = (-1) ^ f.natDegree * ∏ i, ((r i : ℕ) : ZMod p) := by
      rw [← h0, coeff_zero_eq_eval_zero, hsplit, eval_prod]
      simp only [eval_sub, eval_X, eval_C, zero_sub]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h0', ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · obtain ⟨k, hk⟩ := hd1
    refine ⟨k, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hkR : (∑ i, (r i : ℝ)) + (f.coeff (f.natDegree - 1) : ℝ) = (p : ℝ) * k := by
      exact_mod_cast hk
    have : (∑ i, (r i : ℝ) / p) - k = -(f.coeff (f.natDegree - 1) : ℝ) / p := by
      rw [← Finset.sum_div]
      field_simp
      linarith
    rw [this, abs_div, abs_neg, abs_of_pos hp0]
