import OMAStatements.S_arxiv_2306_17816_c2
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_arxiv_2306_17816_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816_c2.main := by
  intro d S _ base step
  have mono (q r : Nat) (h : q ≤ r) :
      S q - predicted d q ≤ S r - predicted d r := by
    induction r, h using Nat.le_induction with
    | base => omega
    | succ n _ ih =>
      have hs := step n
      unfold predicted at *
      omega
  constructor
  · intro sparse
    have exactS (q : Nat) : S q = predicted d q := by
      obtain ⟨r, hqr, hr⟩ := sparse q
      have lower := mono 0 q (Nat.zero_le _)
      have upper := mono q r hqr
      omega
    refine ⟨exactS, ?_⟩
    intro q g s h
    unfold cobordism at h
    rw [exactS q] at h
    unfold predicted at h
    omega
  · intro q g s h r hr
    have hqr := mono q r hr
    unfold cobordism at h
    unfold predicted at *
    omega
