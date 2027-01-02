import OMAStatements.S_mo_422214_c2
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic

open OMA.S_mo_422214_c2

private def move {I : Type} {birth : I → ℕ} {q : ℕ}
    (x : Chain birth q) (t : Op q 1) : Chain birth q where
  gen := x.gen
  stage := fun j => if t j = 0 then birth x.gen else x.stage j
  mono := by
    intro i j hij
    have h := t.monotone hij
    dsimp only
    split
    · split
      · exact le_rfl
      · exact x.valid j
    · rename_i hn
      split
      · rename_i hz
        exfalso
        exact hn (Fin.ext (by have := Fin.le_def.mp h; rw [hz] at this; exact Nat.eq_zero_of_le_zero this))
      · exact x.mono hij
  valid := by
    intro j
    split
    · exact le_rfl
    · exact x.valid j

theorem OMA.solution : type_of% @OMA.S_mo_422214_c2.main := by
  intro I birth T d
  let H := fun (n : ℕ) (t : Op n 1) (F : Cone birth T n) =>
    fun (q : ℕ) (v : Op q n) (x : Chain birth q) => F q v (move x (t.comp v))
  refine ⟨?_, ?_, H, ?_, ?_, ?_, ?_⟩
  · intro n f hf
    exact ⟨fun p q u v x => hf p q u v x.gen, rfl⟩
  · intro n F hf p q u v i
    exact hf p q u v (initial birth i)
  · intro n t F hf p q u v x
    exact hf p q u v (move x (t.comp v))
  · intro n F
    exact ⟨rfl, rfl⟩
  · intro n t f
    rfl
  · intro m n u t F
    rfl
