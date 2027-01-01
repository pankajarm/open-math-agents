import OMAStatements.S_mo_454274_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_454274_c2

theorem OMA.solution : type_of% @OMA.S_mo_454274_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ m hm he D h x hx
    obtain ⟨y, _, hy⟩ := h x hx m hm
    exact hy.symm.trans (he y)
  · intro H K _ _ q hs n s hq
    obtain ⟨r, hr, fix⟩ := hs
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨r x, hr _, ?_⟩
      rw [← map_nsmul, hx, fix s hq]
    · rintro ⟨y, _, hy⟩
      exact ⟨y, hy⟩
  · intro B _ hb
    have small : ∀ z : ZMod 4, (4 : Nat) • z = 0 := by decide
    have two : ∀ z : ZMod 4, z+z = 0 ↔ z = 0 ∨ z = 2 := by decide
    have kernel (x : ZMod 4 × B) : localMap B x = 0 ↔ x = 0 ∨ x = (2, 0) := by
      rcases x with ⟨z,b⟩
      change (z+z,b) = ((0 : ZMod 4),(0 : B)) ↔ (z,b) = (0,0) ∨ (z,b) = (2,0)
      simp only [Prod.mk.injEq, two]
      exact or_and_right
    refine ⟨?_, kernel, ?_⟩
    · intro x
      exact Prod.ext (small x.1) (hb x.2)
    · rintro ⟨r, hr, fix⟩
      let x : ZMod 4 × B := (1,0)
      have hx : x+x = (2,0) := by
        exact Prod.ext (by decide : (1:ZMod 4)+1 = 2) (zero_add (0:B))
      have fixed := fix (2,0) ((kernel _).mpr (Or.inr rfl))
      have h : r x + r x = (2,0) := by rw [← map_add, hx, fixed]
      have h0 := congrArg Prod.fst h
      change (r x).1 + (r x).1 = 2 at h0
      have hz := congrArg Prod.fst (hr x)
      change (r x).1 + (r x).1 = 0 at hz
      exact (by decide : (2:ZMod 4) ≠ 0) (h0.symm.trans hz)
