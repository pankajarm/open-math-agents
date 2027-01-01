import OMAStatements.S_mo_402818_c2
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Algebra.GroupWithZero.Basic

open CategoryTheory OMA.S_mo_402818_c2

theorem OMA.solution : type_of% @OMA.S_mo_402818_c2.main := by
  constructor
  · intro C c z hz
    let go := fun x => Classical.choice (hz x).1
    refine ⟨⟨{ app := go, naturality := ?_ }⟩, ?_, ?_⟩
    · intro x y f
      exact (hz x).2.elim _ _
    · intro x y P h
      exact (h x z (go x)).trans (h y z (go y)).symm
    · intro A F x y
      have hx := Discrete.eq_of_hom (F.map (go x))
      have hy := Discrete.eq_of_hom (F.map (go y))
      exact congrArg Discrete.mk (hx.trans hy.symm)
  · intro M _ _ T z e
    have eqC : ∀ x y : Discrete M, sameComponent x y ↔ x = y := by
      intro x y
      constructor
      · intro h
        have inv : ∀ u v : Discrete M, (u ⟶ v) → (x = u ↔ x = v) := by
          intro u v f
          have huv : u = v := congrArg Discrete.mk (Discrete.eq_of_hom f)
          rw [huv]
        exact (h (x = ·) inv).mp rfl
      · rintro rfl P _
        exact Iff.rfl
    refine ⟨?_, ?_, ?_, eqC, ?_⟩
    · intro x y w
      exact congrArg Discrete.mk (mul_assoc x.as y.as w.as)
    · intro x y
      exact congrArg Discrete.mk (mul_comm x.as y.as)
    · intro x
      exact ⟨congrArg Discrete.mk (one_mul x.as), congrArg Discrete.mk (zero_mul x.as)⟩
    · intro h
      exact one_ne_zero (congrArg Discrete.as ((eqC e z).mp h))
