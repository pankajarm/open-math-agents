import OMAStatements.S_mo_394468_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_394468_c2

theorem OMA.solution : type_of% @OMA.S_mo_394468_c2.main := by
  intro V W av mv aw mw h pos J K
  constructor
  · rintro ⟨⟨symm, lower⟩, _, upper⟩
    have diag (x : V) : h x (J (K x)) = 0 := by
      have hi := upper x
      rw [map_neg] at hi
      exact le_antisymm (lower x) (neg_nonpos.mp hi)
    have off (x y : V) : h x (J (K y)) = 0 := by
      have hh := diag (x+y)
      rw [map_add, AddMonoidHom.add_apply, map_add, map_add, map_add, map_add] at hh
      rw [diag x, diag y, symm y x] at hh
      linarith
    apply LinearMap.ext
    intro x
    change K x = 0
    apply J.injective
    rw [map_zero]
    by_contra hne
    exact (pos _ hne).ne' (off (J (K x)) x)
  · intro hzero
    subst K
    simp [nonpositive]
