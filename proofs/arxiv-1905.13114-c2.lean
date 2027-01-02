import OMAStatements.S_arxiv_1905_13114_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1905_13114_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114_c2.main := by
  intro X ne L _pos d π e tri nn small lower fiber lifts
  have bound (n : ℕ) (x y : X) : |d n x y - arc (π x) (π y)| ≤ 2*e n := by
    obtain ⟨u,v,hu,hv,du,dv⟩ := lifts n x (π y)
    have viaU := tri n x u y
    have viaV := tri n x v y
    have uy := fiber n u y hu
    have vy := fiber n v y hv
    apply abs_le.mpr
    constructor
    · linarith [lower n x y, nn n]
    · unfold arc
      rcases le_total |(π x).val - (π y).val| (L - |(π x).val - (π y).val|) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
  refine ⟨?_, bound, ?_⟩
  · intro b
    obtain ⟨x⟩ := ne
    obtain ⟨u,v,hu,_⟩ := lifts 0 x b
    exact ⟨u,hu⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := small (ε/2) (by linarith)
    refine ⟨N, ?_⟩
    intro n hn x y
    exact lt_of_le_of_lt (bound n x y) (by linarith [hN n hn])
