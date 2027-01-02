import OMAStatements.S_arxiv_2402_10657_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2402_10657_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657_c2.main := by
  intro X M F d u x B c R hb stat _ hc hR coerc cont conserved cross ε he
  let r := min ε R
  have hr : 0 < r := lt_min he hR
  have hε : r ≤ ε := min_le_left _ _
  have bound : r ≤ R := min_le_right _ _
  have pos : 0 < min (c*r^2) (B/2) :=
    lt_min (mul_pos hc (pow_pos hr _)) (by linarith)
  obtain ⟨δ,hd,close⟩ := cont _ pos
  refine ⟨min r δ, lt_min hr hd, ?_⟩
  intro y mass near t ht
  obtain ⟨hy,hδ⟩ := lt_min_iff.mp near
  obtain ⟨small,neg⟩ := lt_min_iff.mp (close y mass hδ)
  constructor
  · by_contra! far
    obtain ⟨s,hs,_,eq⟩ := cross y t r ht hy (hε.trans far)
    obtain ⟨ms,fs⟩ := conserved y s hs
    have z := coerc (u y s) (ms.trans mass) (eq.le.trans bound)
    rw [eq,fs] at z
    exact (not_le_of_gt small) z
  · rw [(conserved y t ht).2]
    linarith
