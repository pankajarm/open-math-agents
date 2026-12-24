import OMAStatements.S_mo_439500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439500.main := by
  intro F hF hc
  have h : ∃ n, ¬ (F n).Countable := by
    by_contra hcon
    push_neg at hcon
    exact hc (Set.countable_iUnion hcon)
  obtain ⟨n, hn⟩ := h
  obtain ⟨D, hD, hne, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable (hF n) hn
  exact ⟨D, hD, hne, hsub.trans (Set.subset_iUnion F n)⟩
