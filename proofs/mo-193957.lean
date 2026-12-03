import OMAStatements.S_mo_193957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ h
  have hc : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    have ha : a ∈ Subgroup.zpowers g := by
      rw [Subgroup.zpowers_eq_closure, h]; trivial
    have hb : b ∈ Subgroup.zpowers g := by
      rw [Subgroup.zpowers_eq_closure, h]; trivial
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [← zpow_add, ← zpow_add, add_comm]
  have := hc (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert this
  decide
