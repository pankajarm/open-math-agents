import OMAStatements.S_mo_464419_c2
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic

open OMA.S_mo_464419_c2

theorem OMA.solution : type_of% @OMA.S_mo_464419_c2.main := by
  have contract (f : Based) : homotopy f nullMap := by
    let H (n : ℕ) (x t : Bits n) : Bits n :=
      fun i => if t i then false else f.map n x i
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro n x
      funext i
      simp [H, base]
    · intro n x
      funext i
      simp [H, top, base, nullMap]
    · intro n t _
      funext i
      dsimp [H]
      rw [f.point]
      simp [base]
    · intro m n α hα x t _
      funext i
      simp [H, f.natural m n α hα]
  refine ⟨contract, ?_⟩
  rintro ⟨D, onto, respects⟩
  obtain ⟨f, hf⟩ := onto 0
  obtain ⟨g, hg⟩ := onto 1
  have h := (respects f nullMap (contract f)).trans (respects g nullMap (contract g)).symm
  omega
