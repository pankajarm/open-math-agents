import OMAStatements.S_mo_421221
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · rintro h ⟨κ, h1, h2⟩
    have a : δ.card < κ := Cardinal.lt_ord.mp h1
    have b : κ ≤ γ.card := Cardinal.ord_le.mp h2
    exact lt_irrefl _ (h.trans_lt (a.trans_le b))
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨γ.card, Cardinal.lt_ord.mpr h', Cardinal.ord_card_le γ⟩
