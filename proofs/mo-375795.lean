import OMAStatements.S_mo_375795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have key : ∀ b : V → Bool, OMA.S_mo_375795.feasible M W b ↔ OMA.S_mo_375795.cnf M W b := by
    intro b
    unfold OMA.S_mo_375795.feasible OMA.S_mo_375795.cnf OMA.S_mo_375795.blackCount
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have := h1 t ht
        revert this; cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
      · have := h2 t ht
        revert this; cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
    · rintro ⟨h1, h2⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have := h1 t ht
        revert this; cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
      · have := h2 t ht
        revert this; cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
  exact ⟨fun ⟨b, h⟩ => ⟨b, (key b).1 h⟩, fun ⟨b, h⟩ => ⟨b, (key b).2 h⟩⟩
