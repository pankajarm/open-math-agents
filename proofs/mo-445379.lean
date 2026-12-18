import OMAStatements.S_mo_445379
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  intro l h
  have hper : ∀ l : List OMA.S_mo_445379.Patch,
      OMA.S_mo_445379.period ⟨0, -1, 0, 0, 1, 0⟩ l = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [OMA.S_mo_445379.period, ih, add_zero]
      have hz : (fun p => OMA.S_mo_445379.value ⟨0, -1, 0, 0, 1, 0⟩ (c.u p) (c.v p))
          = fun _ => 0 := by
        funext p
        rw [c.cr p]
        simp only [OMA.S_mo_445379.value]
        ring
      rw [hz, c.zero]
  have h1 := h ⟨0, -1, 0, 0, 1, 0⟩
  rw [hper] at h1
  norm_num [OMA.S_mo_445379.cup, OMA.S_mo_445379.alpha] at h1
