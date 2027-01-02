import OMAStatements.S_arxiv_1905_03369_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1905_03369_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369_c2.main := by
  intro p dp r I b hb asym bound
  have bad : ∀ s ≤ b, tail p dp r s ≤ -1 := by
    intro s sb
    obtain ⟨hd,hr⟩ := asym s sb
    have hs : s ≤ -4 := sb.trans hb
    have h0 : s ≤ 0 := by linarith
    have ht : s * ((p s)^2 - dp s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 (sub_nonneg.mpr (hd.trans (sq_nonneg _)))
    have sq : 16 ≤ s^2 := by nlinarith [sq_nonneg (s+4)]
    have hr' : r s ≤ -s := by
      by_contra! gt
      have hh := mul_pos (show 0 < r s + s by linarith) (show 0 < r s - s by linarith)
      nlinarith [sq_nonneg (s+1)]
    have hfrac : -1 ≤ 1 / (8*s) := by
      rw [le_div_iff_of_neg (by linarith : 8*s < 0)]
      linarith
    unfold tail
    nlinarith [sq_nonneg (s+1)]
  refine ⟨bad, ?_⟩
  intro M
  refine ⟨min b (M-I b+b-1), min_le_left _ _, ?_⟩
  intro a ha
  obtain ⟨ab,h⟩ := le_min_iff.mp ha
  have estimate := bound a b (-1) ab le_rfl (fun s _ hs => bad s hs)
  linarith
