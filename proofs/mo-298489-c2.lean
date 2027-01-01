import OMAStatements.S_mo_298489_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi

open OMA.S_mo_298489_c2

theorem OMA.solution : type_of% @OMA.S_mo_298489_c2.main := by
  intro C g d e m N i q ev H hg hd nag rr inj sur exactseq sep hol
  have positive : 0 < N := by omega
  have get : ∀ x z, q x z = 1 → ∀ a, phi i q ev a x z = i x (ev x a) := by
    intro x z hz a
    change ev x a • i x (q x z) = i x (ev x a)
    rw [hz,← map_smul,smul_eq_mul,mul_one]
  have faithful : Function.Injective (phi i q ev) := by
    intro a b h
    apply sep
    intro x
    obtain ⟨z,hz⟩ := sur x 1
    apply inj x
    rw [← get x z hz,← get x z hz,h]
  have linear : ∀ a b (c : ℂ), phi i q ev (a + c • b) =
      phi i q ev a + c • phi i q ev b := by
    intro a b c
    funext x
    simp [phi,add_smul,smul_smul]
  have nil : ∀ a b x, (phi i q ev a x).comp (phi i q ev b x) = 0 := by
    intro a b x
    apply LinearMap.ext
    intro z
    simp [phi,exactseq]
  refine ⟨by omega,faithful,linear,nil,?_⟩
  let a := fun _ : Fin N => (1 : ℂ)
  refine ⟨_,hol a,?_,nil a a⟩
  intro h
  have zero : phi i q ev 0 = 0 := by
    funext x
    simp [phi]
  have bad := congrFun (faithful (h.trans zero.symm)) ⟨0,positive⟩
  exact one_ne_zero bad
