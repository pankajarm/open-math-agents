import OMAStatements.S_mo_326530_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.CharP.Basic

open OMA.S_mo_326530_c2

theorem OMA.solution : type_of% @OMA.S_mo_326530_c2.main := by
  intro k R _ _ _ line ψ sq cube app sep
  have fixed : ∀ l : List kˣ, ψ (diagSum line l) = diagSum line l := by
    intro l
    induction l with
    | nil => exact map_zero ψ
    | cons u l ih =>
      rw [diagSum, map_add, ih, cube, pow_succ, sq, one_mul]
  have hid : ∀ x, ψ x = x := by
    intro x
    apply sub_eq_zero.mp
    apply sep
    intro n
    obtain ⟨l,m,y,hy⟩ := app x n
    refine ⟨ψ y - y, ?_⟩
    rw [hy, map_add, map_sub, fixed, fixed, map_nsmul, add_sub_add_left_eq_sub,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_sub]
  refine ⟨hid, ?_⟩
  intro U V _ _ i δ h₀ h₁
  have hi : Function.Injective δ := by
    intro x y h
    have hk : δ (x-y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨w,hw⟩ := (h₁ _).mp hk
    rw [hid, sub_self] at hw
    exact sub_eq_zero.mp hw.symm
  refine ⟨fun x => (h₀ x).mp (sub_eq_zero.mpr (hid x)), hi, ?_⟩
  intro m n h
  exact Int.cast_injective (α := R) (hi h)
